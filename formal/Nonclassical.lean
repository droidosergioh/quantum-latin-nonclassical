module

public import Nonclassical.Angle
public import Nonclassical.Classical

/-!
# A quantitative bound with one nonclassical output

See `Nonclassical.angle` for the bound on a pair of distinct nonorthogonal
rays, `Nonclassical.upper` for the size bound, and `Nonclassical.problem16`
for the case of n - 3 outputs.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n}

/-- Compare x to one different row in all t outputs. The supports are
disjoint and miss the column of x. Each output other than i needs at
least one position, leaving at most n - t positions for i. -/
theorem support_bound (h : IsFamily v) (i : Fin t) (x : Cell n) (r : Fin n)
    (hr : x.1 ≠ r) : (support (v i) x r).card ≤ n - t := by
  let S (j : Fin t) := support (v j) x r
  have diff (c : Fin n) : x ≠ (r,c) := fun e => hr (congrArg Prod.fst e)
  have dis : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint S := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    intro c hj hk
    exact mem_support.mp hk ((h.pair j k hjk).exclusive (diff c) (mem_support.mp hj))
  have sub : univ.biUnion S ⊆ univ.erase x.2 := by
    intro c hc
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
    exact mem_erase.mpr ⟨fun e => mem_support.mp hj
      ((h.square j).along_col (diff c) e.symm), mem_univ _⟩
  have pack : ∑ j, (S j).card ≤ n - 1 := by
    rw [← card_biUnion dis]
    exact (card_le_card sub).trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have rest : t - 1 ≤ ∑ j ∈ univ.erase i, (S j).card := by
    calc
      _ = ∑ _j ∈ univ.erase i, 1 := by simp
      _ ≤ _ := sum_le_sum (fun j _ => card_pos.mpr ((h.square j).support_nonempty x r))
  have split := sum_erase_add univ (fun j => (S j).card) (mem_univ i)
  have hn := x.1.pos
  have ht := i.pos
  change (S i).card ≤ n - t
  omega

/-- A local form of the bound, using the actual size of the selected
support. Strict positivity of the real gap is obtained before any
subtractions in ℕ are cast to ℝ. -/
theorem missing_bound (ht : 0 < t) (h : IsFamily v) (i : Fin t)
    (x : Cell n) (r : Fin n) (miss : ∀ c, ray (v i x) ≠ ray (v i (r,c))) :
    t + 2 < n ∧ t ^ 2 ≤ (support (v i) x r).card * (n - t - 2) ^ 2 := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have point (c : Fin n) (hc : c ∈ support (v i) x r) :
      overlap (v i) x (r,c) * t ≤ (n : ℝ) - t - 2 :=
    angle_mul h i x (r,c) (miss c) (mem_support.mp hc)
  obtain ⟨a,ha⟩ := (h.square i).support_nonempty x r
  have ha' : 0 < overlap (v i) x (r,a) := norm_pos_iff.mpr (mem_support.mp ha)
  have gap : 0 < (n : ℝ) - t - 2 := (mul_pos ha' ht').trans_le (point a ha)
  have gapNat : t + 2 < n := by
    exact_mod_cast (show (t : ℝ) + 2 < n by linarith only [gap])
  refine ⟨gapNat, ?_⟩
  have bound : (t : ℝ) ^ 2 ≤ ((support (v i) x r).card : ℝ) * ((n : ℝ) - t - 2) ^ 2 := by
    calc
      _ = ∑ c ∈ support (v i) x r, mass (v i) x (r,c) * (t : ℝ) ^ 2 := by
        rw [← sum_mul, (h.square i).support_mass, one_mul]
      _ ≤ ∑ _c ∈ support (v i) x r, ((n : ℝ) - t - 2) ^ 2 := by
        apply sum_le_sum
        intro c hc
        rw [mass, ← mul_pow]
        exact (sq_le_sq₀ (mul_nonneg (overlap_nonneg _ _ _) ht'.le) gap.le).mpr (point c hc)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have castGap : ((n - t - 2 : ℕ) : ℝ) = (n : ℝ) - t - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n - t), Nat.cast_sub (by omega : t ≤ n)]
    norm_num
  rw [← castGap] at bound
  exact_mod_cast bound

/-- If at least one of the t pairwise orthogonal squares is nonclassical,
then the gap n - t exceeds two and satisfies the quantitative bound.
Both conclusions are statements in natural numbers. -/
theorem upper (ht : 0 < t) (h : IsFamily v)
    (hnc : ∃ i : Fin t, IsNonclassical (v i)) :
    t + 2 < n ∧ t ^ 2 ≤ (n - t) * (n - t - 2) ^ 2 := by
  obtain ⟨i,hi⟩ := hnc
  obtain ⟨x,r,miss⟩ := (nonclassical_iff_missing _).mp hi
  have hr : x.1 ≠ r := by
    rintro rfl
    exact miss x.2 rfl
  obtain ⟨gap,bound⟩ := missing_bound ht h i x r miss
  exact ⟨gap, bound.trans (Nat.mul_le_mul_right _ (support_bound h i x r hr))⟩

/-- Equivalent hypothesis expressed directly by nonzero projections. -/
theorem upper_of_two_projections (ht : 0 < t) (h : IsFamily v)
    (hs : ∃ i : Fin t, TwoProjections (v i)) :
    t + 2 < n ∧ t ^ 2 ≤ (n - t) * (n - t - 2) ^ 2 := by
  obtain ⟨i,hi⟩ := hs
  exact upper ht h ⟨i,(nonclassical_iff_two (h.square i)).mpr hi⟩

section Sets
variable {S : Set (Square n)}

/-- Enumerate an arbitrary t-element set of squares. A positive natural
cardinality also certifies finiteness of the set. -/
private theorem enumerate (ht : 0 < t) (hcard : S.ncard = t)
    (hs : ∀ s ∈ S, IsSquare s) (hp : S.Pairwise IsOrthogonal) :
    ∃ w : Family t n, IsFamily w ∧ Set.range w = S := by
  let : Fintype S := (Set.finite_of_ncard_pos (ht.trans_eq hcard.symm)).fintype
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hcard)).symm
  let w : Family t n := fun i => (e i).val
  refine ⟨w, ⟨fun i => hs _ (e i).property, ?_⟩, ?_⟩
  · intro i j hij
    exact hp (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he)))
  · ext s
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hmem
      obtain ⟨i,hi⟩ := e.surjective ⟨s,hmem⟩
      exact ⟨i,congrArg Subtype.val hi⟩

/-- The angle inequality for a member of an unindexed set of squares. -/
theorem angle_set (ht : 0 < t) (hcard : S.ncard = t)
    (hs : ∀ s ∈ S, IsSquare s) (hp : S.Pairwise IsOrthogonal)
    {s : Square n} (hm : s ∈ S) (x y : Cell n)
    (hd : ray (s x) ≠ ray (s y)) (hne : inner ℂ (s x) (s y) ≠ 0) :
    0 < ‖inner ℂ (s x) (s y)‖ ∧
    ‖inner ℂ (s x) (s y)‖ ≤ ((n : ℝ) - t - 2) / t := by
  obtain ⟨w,hw,he⟩ := enumerate ht hcard hs hp
  rw [← he] at hm
  obtain ⟨i,rfl⟩ := hm
  exact angle hw i x y hd hne

/-- Set formulation of the quantitative upper bound. Only one member
needs to have two rows with different sets of rays. -/
theorem upper_set (ht : 0 < t) (hcard : S.ncard = t)
    (hs : ∀ s ∈ S, IsSquare s) (hp : S.Pairwise IsOrthogonal)
    (hnc : ∃ s ∈ S, IsNonclassical s) :
    t + 2 < n ∧ t ^ 2 ≤ (n - t) * (n - t - 2) ^ 2 := by
  obtain ⟨w,hw,he⟩ := enumerate ht hcard hs hp
  rw [← he] at hnc
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hnc
  exact upper ht hw ⟨i,hi⟩

end Sets

/-- Explicit form of the asymptotic statement, with coefficient one on
the cube-root error for every admissible order. -/
theorem gap_bound (ht : 0 < t) (h : IsFamily v)
    (hnc : ∃ i : Fin t, IsNonclassical (v i)) :
    (n : ℝ) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) - t := by
  obtain ⟨hg,hu⟩ := upper ht h hnc
  have hc : t ^ 2 ≤ (n - t) * (n - t) ^ 2 :=
    hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2))
  have hr : (t : ℝ) ^ 2 ≤ ((n - t : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hc
  rw [Nat.cast_sub (by omega : t ≤ n)] at hr
  let b := (n : ℝ) - t
  let q := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast (show t ≤ n by omega))
  have hq : 0 ≤ q := Real.rpow_nonneg hn _
  have cube : q ^ 3 = n := by
    unfold q
    rw [← Real.rpow_mul_natCast hn]
    norm_num
  have square : (n : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    unfold q
    rw [← Real.rpow_mul_natCast hn]
    norm_num
  rw [square]
  change q ^ 2 - q ≤ b
  by_cases big : q ^ 2 ≤ b
  · exact (sub_le_self _ hq).trans big
  have small := le_of_not_ge big
  have root : Real.sqrt b ≤ q := (Real.sqrt_le_left hq).mpr small
  have hs : (t : ℝ) ≤ Real.sqrt b * b := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg b) hb)).mp
    rw [mul_pow, Real.sq_sqrt hb]
    exact hr
  have htq : (t : ℝ) ≤ q * b := hs.trans (mul_le_mul_of_nonneg_right root hb)
  have nb : (n : ℝ) = b + t := (sub_add_cancel _ _).symm
  apply le_of_mul_le_mul_left _ (show 0 < q + 1 by linarith only [hq])
  linarith only [cube, htq, nb, hq]

section Problem16

private lemma gap_three_impossible (hn : 5 ≤ n) :
    ¬ ((n - 3) ^ 2 ≤ (n - (n - 3)) * (n - (n - 3) - 2) ^ 2) := by
  rw [show n - (n - 3) = 3 by omega]
  exact not_le.mpr ((show 3 * (3 - 2) ^ 2 < 2 ^ 2 by decide).trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ n - 3) 2))

/-- Ball and Simoens, Problem 16. For n ≥ 5, every output of any
family of n - 3 orthogonal quantum Latin squares is classical. -/
theorem problem16 {w : Family (n - 3) n} (hn : 5 ≤ n) (h : IsFamily w) :
    ∀ i : Fin (n - 3), IsClassical (w i) := by
  intro i
  apply (classical_iff (h.square i)).mpr
  intro hi
  exact gap_three_impossible hn (upper (by omega) h ⟨i,hi⟩).2

/-- At n = 3 there are no outputs. No family hypotheses are needed. -/
theorem problem16_three (w : Family (3 - 3) 3) :
    ∀ i : Fin (3 - 3), IsClassical (w i) := fun i => Fin.elim0 i

/-- The simultaneous Latin labels form a family of ordinary mutually
orthogonal Latin squares, with a choice of basis for each output. -/
theorem problem16_labels {w : Family (n - 3) n} (hn : n = 3 ∨ 5 ≤ n)
    (h : IsFamily w) : HasClassicalLabels w := by
  apply h.classical_labels_iff.mpr
  rcases hn with rfl | hn
  · exact problem16_three w
  · exact problem16 hn h

/-- Using extended cardinality ensures that the zero-output case
specifies the empty set even when the ambient type is infinite. -/
theorem problem16_set {S : Set (Square n)} (hn : n = 3 ∨ 5 ≤ n)
    (hcard : S.encard = ↑(n - 3 : ℕ))
    (hs : ∀ s ∈ S, IsSquare s) (hp : S.Pairwise IsOrthogonal) :
    ∀ s ∈ S, IsClassical s := by
  rcases hn with rfl | hn
  · have he : S = ∅ := Set.encard_eq_zero.mp (by simpa using hcard)
    simp [he]
  · have hc : S.ncard = n - 3 := by rw [Set.ncard_def, hcard, ENat.toNat_natCast]
    intro s hm
    apply (classical_iff (hs s hm)).mpr
    intro hi
    exact gap_three_impossible hn (upper_set (by omega) hc hs hp ⟨s,hm,hi⟩).2

end Problem16
end Nonclassical
