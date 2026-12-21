module

public import Nonclassical

/-!
# A third ray in a plane

The two-dimensional obstruction uses any selected output of the family.
Its consequence for a two-term expansion is stated for any orthonormal
basis consisting of entries, including every row and column.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n}

lemma IsSquare.inner_self {s : Square n} (hs : IsSquare s) (x : Cell n) :
    inner ℂ (s x) (s x) = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hs.unit]

/-- The competing coordinates each contribute one, even when u is
a unit vector that does not occur in the square. -/
theorem IsFamily.sum_weight_other (h : IsFamily v) (i : Fin t)
    (u : Space n) (hu : ‖u‖ = 1) (y : Cell n) :
    ∑ z, weight (v i) u z * otherMass v i y z = (t : ℝ) + 1 := by
  have row : ∑ z : Cell n, weight (v i) u z * (if y.1 = z.1 then 1 else 0) = 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [mul_ite, (h.square i).row_weight, hu]
  have col : ∑ z : Cell n, weight (v i) u z * (if y.2 = z.2 then 1 else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [mul_ite, (h.square i).col_weight, hu]
  have each (j : Fin t) (hj : j ∈ univ.erase i) :
      ∑ z, weight (v i) u z * mass (v j) y z = 1 := by
    have e := (h.pair i j (mem_erase.mp hj).1.symm).joint_weight u (v j y)
    rw [hu, (h.square j).unit, one_pow, mul_one] at e
    exact e
  simp only [otherMass, mul_add, mul_sum, sum_add_distrib]
  rw [row, col, sum_comm, sum_congr rfl each, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
  ring

namespace Plane

lemma pythagoras {a b : Space n} (h : inner ℂ a b = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h

lemma norm_pair {x y : Space n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : inner ℂ x y = 0) (a b : ℂ) :
    ‖a • x + b • y‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hh : inner ℂ (a • x) (b • y) = 0 := by
    simp [inner_smul_left, inner_smul_right, ho]
  rw [pythagoras hh, norm_smul, norm_smul, hx, hy, mul_one, mul_one]

/-- Equality in Bessel's inequality for two orthogonal unit vectors. -/
lemma span_of_mass {s : Square n} (h : IsSquare s) {x y z : Cell n}
    (ho : inner ℂ (s x) (s y) = 0)
    (hm : mass s z x + mass s z y = 1) :
    s z ∈ Submodule.span ℂ {s x, s y} := by
  let a := inner ℂ (s x) (s z)
  let b := inner ℂ (s y) (s z)
  let p := a • s x + b • s y
  have hx : inner ℂ (s x) (s z - p) = 0 := by
    simp [p, a, inner_sub_right, inner_add_right, inner_smul_right, h.unit, ho]
  have hy : inner ℂ (s y) (s z - p) = 0 := by
    simp [p, b, inner_sub_right, inner_add_right, inner_smul_right, h.unit,
      inner_eq_zero_symm.mp ho]
  have hp : inner ℂ p (s z - p) = 0 := by
    rw [show p = a • s x + b • s y from rfl, inner_add_left,
      inner_smul_left, inner_smul_left, hx, hy]
    simp
  have hnorm : ‖p‖ ^ 2 = 1 := by
    rw [mass, mass, overlap_symm s z x, overlap_symm s z y] at hm
    exact (norm_pair (h.unit x) (h.unit y) ho a b).trans hm
  have e := pythagoras hp
  rw [add_sub_cancel, h.unit, one_pow, hnorm] at e
  have hzero : s z - p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [e]))
  exact Submodule.mem_span_pair.mpr ⟨a,b,(sub_eq_zero.mp hzero).symm⟩

lemma pair_span {s : Square n} (h : IsSquare s) {x y : Cell n}
    (ho : inner ℂ (s x) (s y) = 0) (U : Submodule ℂ (Space n))
    (dim : Module.finrank ℂ U = 2) (hx : s x ∈ U) (hy : s y ∈ U) :
    Submodule.span ℂ {s x, s y} = U := by
  let f : Bool → Space n := fun b => if b then s y else s x
  have on : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a <;> cases b <;> simp [f, h.unit, ho, inner_eq_zero_symm.mp ho]
  have r : Set.range f = {s x, s y} := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp [f]
    · rintro (rfl | hz)
      · exact ⟨false,rfl⟩
      · exact ⟨true,(show z = s y from hz).symm⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  · rw [← r, finrank_span_eq_card on.linearIndependent, dim, Fintype.card_bool]

end Plane

/-- Two nonzero terms along orthogonal entries force n ≥ 2(t+1).
The third ray is represented by a • v_x + b • v_y. -/
theorem plane_of_combination (h : IsFamily v) (i : Fin t) (x y z : Cell n)
    (ho : inner ℂ (v i x) (v i y) = 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a • v i x + b • v i y = v i z) : 2 * (t + 1) ≤ n := by
  have hs := h.square i
  have hxy : x ≠ y := by
    rintro rfl
    rw [hs.inner_self] at ho
    exact one_ne_zero ho
  have hyx := inner_eq_zero_symm.mp ho
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    rw [← Plane.norm_pair (hs.unit x) (hs.unit y) ho, he, hs.unit, one_pow]
  let u := star b • v i x + (-star a) • v i y
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold u
    rw [Plane.norm_pair (hs.unit x) (hs.unit y) ho, norm_neg, norm_star,
      norm_star, add_comm, hab, one_pow]
  have ueq (c : Cell n) : inner ℂ u (v i c) =
      b * inner ℂ (v i x) (v i c) - a * inner ℂ (v i y) (v i c) := by
    simp only [u, inner_add_left, inner_smul_left, starRingEnd_apply, star_star,
      star_neg, neg_mul, sub_eq_add_neg]
  have zeq (c : Cell n) : inner ℂ (v i z) (v i c) =
      star a * inner ℂ (v i x) (v i c) + star b * inner ℂ (v i y) (v i c) := by
    rw [← he, inner_add_left, inner_smul_left, inner_smul_left]
    rfl
  have hzx : inner ℂ (v i z) (v i x) ≠ 0 := by
    rw [zeq, hs.inner_self, hyx]
    simp [ha]
  have hzy : inner ℂ (v i z) (v i y) ≠ 0 := by
    rw [zeq, hs.inner_self, ho]
    simp [hb]
  have hnx : z ≠ x := fun e => hzy (e.symm ▸ ho)
  have hny : z ≠ y := fun e => hzx (e.symm ▸ hyx)
  have hux : inner ℂ u (v i x) = b := by rw [ueq, hs.inner_self, hyx]; ring
  have huy : inner ℂ u (v i y) = -a := by rw [ueq, hs.inner_self, ho]; ring
  have huz : inner ℂ u (v i z) = 0 := by
    rw [← he, inner_add_right, inner_smul_right, inner_smul_right, hux, huy]
    ring
  have weights : weight (v i) u x + weight (v i) u y = 1 := by
    rw [weight, weight, hux, huy, norm_neg, add_comm, hab]
  have off (c : Cell n) (hc : inner ℂ u (v i c) ≠ 0) (hx : x ≠ c) (hy : y ≠ c) :
      otherMass v i x c + otherMass v i y c + otherMass v i z c ≤ 1 := by
    have hz : z ≠ c := fun e => hc (e ▸ huz)
    by_cases hxc : inner ℂ (v i x) (v i c) = 0
    · have hyc : inner ℂ (v i y) (v i c) ≠ 0 := by
        intro e
        exact hc (by rw [ueq, hxc, e]; ring)
      have hzc : inner ℂ (v i z) (v i c) ≠ 0 := by
        rw [zeq, hxc, mul_zero, zero_add]
        exact mul_ne_zero (star_ne_zero.mpr hb) hyc
      rw [h.otherMass_zero i hy hyc, h.otherMass_zero i hz hzc, add_zero, add_zero]
      exact h.otherMass_le i hx
    rw [h.otherMass_zero i hx hxc, zero_add]
    by_cases hyc : inner ℂ (v i y) (v i c) = 0
    · have hzc : inner ℂ (v i z) (v i c) ≠ 0 := by
        rw [zeq, hyc, mul_zero, add_zero]
        exact mul_ne_zero (star_ne_zero.mpr ha) hxc
      rw [h.otherMass_zero i hz hzc, add_zero]
      exact h.otherMass_le i hy
    rw [h.otherMass_zero i hy hyc, zero_add]
    exact h.otherMass_le i hz
  let d : ℝ := t + 1
  let W := weight (v i) u
  have step (c : Cell n) :
      W c * (otherMass v i x c + otherMass v i y c + otherMass v i z c) ≤
        W c + (if x = c then W x * d else 0) + (if y = c then W y * d else 0) := by
    have wn : 0 ≤ W c := sq_nonneg _
    by_cases hx : x = c
    · subst c
      rw [ite_eq_left (rfl : x = x), ite_eq_right hxy.symm, h.otherMass_self,
        h.otherMass_zero i hnx hzx]
      unfold d
      linarith only [mul_le_mul_of_nonneg_left (h.otherMass_le i hxy.symm) wn]
    by_cases hy : y = c
    · subst c
      rw [ite_eq_right hxy, ite_eq_left (rfl : y = y), h.otherMass_self,
        h.otherMass_zero i hny hzy]
      unfold d
      linarith only [mul_le_mul_of_nonneg_left (h.otherMass_le i hxy) wn]
    rw [ite_eq_right hx, ite_eq_right hy, add_zero, add_zero]
    by_cases hc : inner ℂ u (v i c) = 0
    · simp [W, weight, hc]
    exact mul_le_of_le_one_right wn (off c hc hx hy)
  have e := sum_le_sum (s := univ) (fun c _ => step c)
  simp only [W, d, mul_add, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    h.sum_weight_other i u hu, hs.total_weight, hu, one_pow, mul_one] at e
  have bound : 2 * ((t : ℝ) + 1) ≤ n := by
    linarith only [e, congrArg (fun r : ℝ => r * (t + 1)) weights]
  exact_mod_cast bound

theorem plane_span (h : IsFamily v) (i : Fin t) (x y z : Cell n)
    (ho : inner ℂ (v i x) (v i y) = 0)
    (hx : ray (v i z) ≠ ray (v i x)) (hy : ray (v i z) ≠ ray (v i y))
    (hz : v i z ∈ Submodule.span ℂ {v i x, v i y}) : 2 * (t + 1) ≤ n := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hz
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at he
    have hb : b ≠ 0 := fun e => (h.square i).nz z (by rw [← he,e,zero_smul])
    exact hy ((ray_eq_iff _ _).mpr ⟨b,hb,he.symm⟩).symm
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at he
    exact hx ((ray_eq_iff _ _).mpr ⟨a,ha,he.symm⟩).symm
  exact plane_of_combination h i x y z ho ha hb he

/-- Lemma l:plane. The first two rays are automatically distinct by
orthogonality of their unit representatives. -/
theorem plane (h : IsFamily v) (i : Fin t) (U : Submodule ℂ (Space n))
    (dim : Module.finrank ℂ U = 2) (x y z : Cell n)
    (mx : v i x ∈ U) (my : v i y ∈ U) (mz : v i z ∈ U)
    (ho : inner ℂ (v i x) (v i y) = 0)
    (hx : ray (v i z) ≠ ray (v i x)) (hy : ray (v i z) ≠ ray (v i y)) :
    2 * (t + 1) ≤ n := by
  apply plane_span h i x y z ho hx hy
  rw [Plane.pair_span (h.square i) ho U dim mx my]
  exact mz

/-- A useful two-coefficient form that only needs the squared overlaps. -/
theorem no_two_mass (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t)
    {x y z : Cell n} (ho : inner ℂ (v i x) (v i y) = 0)
    (hx : mass (v i) z x ≠ 0) (hy : mass (v i) z y ≠ 0) :
    mass (v i) z x + mass (v i) z y ≠ 1 := by
  intro e
  have hs := h.square i
  have nx : ray (v i z) ≠ ray (v i x) := by
    intro hzx
    have h1 : mass (v i) z x = 1 := by rw [mass, (hs.overlap_eq_one_iff _ _).mpr hzx, one_pow]
    exact hy (by linarith only [e,h1])
  have ny : ray (v i z) ≠ ray (v i y) := by
    intro hzy
    have h1 : mass (v i) z y = 1 := by rw [mass, (hs.overlap_eq_one_iff _ _).mpr hzy, one_pow]
    exact hx (by linarith only [e,h1])
  exact small.not_ge (plane_span h i x y z ho nx ny (Plane.span_of_mass hs ho e))

/-- The nonzero positions in any basis drawn from one output. -/
def basisSupport (s : Square n) (x : Cell n) (f : Fin n → Cell n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun c => inner ℂ (s x) (s (f c)) ≠ 0)

lemma mem_basisSupport {s : Square n} {x : Cell n} {f : Fin n → Cell n} {c : Fin n} :
    c ∈ basisSupport s x f ↔ inner ℂ (s x) (s (f c)) ≠ 0 := by
  classical
  simp [basisSupport]

lemma sum_basisSupport {s : Square n} (hs : IsSquare s) (x : Cell n)
    (f : Fin n → Cell n) (hf : IsBasis (fun c => s (f c))) :
    ∑ c ∈ basisSupport s x f, mass s x (f c) = 1 := by
  classical
  obtain ⟨B,hB⟩ := hf
  unfold basisSupport
  rw [sum_filter_of_ne (fun _ _ => mass_ne.mp)]
  simpa only [mass, overlap, hB, hs.unit, one_pow] using B.sum_sq_norm_inner_left (s x)

/-- If n < 2(t+1), the expansion on any such basis cannot have two terms. -/
theorem no_two_expansion (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t)
    (x : Cell n) (f : Fin n → Cell n) (hf : IsBasis (fun c => v i (f c))) :
    (basisSupport (v i) x f).card ≠ 2 := by
  intro e
  obtain ⟨c,d,hcd,hd⟩ := card_eq_two.mp e
  have hsum := sum_basisSupport (h.square i) x f hf
  rw [hd, sum_pair hcd] at hsum
  obtain ⟨B,hB⟩ := hf
  have ho := B.orthonormal.inner_eq_zero hcd
  rw [hB] at ho
  exact no_two_mass h small i ho
    (mass_ne.mpr (mem_basisSupport.mp (show c ∈ basisSupport (v i) x f by rw [hd]; simp)))
    (mass_ne.mpr (mem_basisSupport.mp (show d ∈ basisSupport (v i) x f by rw [hd]; simp))) hsum

theorem no_two_row (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t)
    (x : Cell n) (r : Fin n) : (support (v i) x r).card ≠ 2 :=
  no_two_expansion h small i x (fun c => (r,c)) ((h.square i).row r)

theorem no_two_col (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t)
    (x : Cell n) (c : Fin n) :
    (basisSupport (v i) x (fun r => (r,c))).card ≠ 2 :=
  no_two_expansion h small i x _ ((h.square i).col c)

/-- Index a finite set of squares while retaining the selected member. -/
lemma family_of_member {S : Set (Square n)} {s : Square n} (ht : 0 < t)
    (hcard : S.ncard = t) (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (hm : s ∈ S) : ∃ (w : Family t n) (i : Fin t), IsFamily w ∧ w i = s := by
  let : Fintype S := (Set.finite_of_ncard_pos (ht.trans_eq hcard.symm)).fintype
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hcard)).symm
  refine ⟨fun i => (e i).val, e.symm ⟨s,hm⟩, ⟨fun i => hs _ (e i).property, ?_⟩, ?_⟩
  · intro i j hij
    exact hp (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he)))
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨s,hm⟩)

theorem plane_set {S : Set (Square n)} {s : Square n} (ht : 0 < t)
    (hcard : S.ncard = t) (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (hm : s ∈ S) (U : Submodule ℂ (Space n)) (dim : Module.finrank ℂ U = 2)
    (x y z : Cell n) (mx : s x ∈ U) (my : s y ∈ U) (mz : s z ∈ U)
    (ho : inner ℂ (s x) (s y) = 0)
    (hx : ray (s z) ≠ ray (s x)) (hy : ray (s z) ≠ ray (s y)) :
    2 * (t + 1) ≤ n := by
  obtain ⟨w,i,h,rfl⟩ := family_of_member ht hcard hs hp hm
  exact plane h i U dim x y z mx my mz ho hx hy

theorem no_two_expansion_set {S : Set (Square n)} {s : Square n} (ht : 0 < t)
    (hcard : S.ncard = t) (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (hm : s ∈ S) (small : n < 2 * (t + 1))
    (x : Cell n) (f : Fin n → Cell n) (hf : IsBasis (fun c => s (f c))) :
    (basisSupport s x f).card ≠ 2 := by
  obtain ⟨w,i,h,rfl⟩ := family_of_member ht hcard hs hp hm
  exact no_two_expansion h small i x f hf

end Nonclassical
