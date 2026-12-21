module

public import Nonclassical.Coordinates

/-!
# Occurrences of one ray and the competing projections

For one output i and a cell x, S = occ (v i) x consists of all cells
on that ray. Each competing coordinate is orthonormal on S. The finite
sum q is identified with a squared norm of an orthogonal projection.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {s : Square n} {v : Family t n} {i : Fin t}

def occ (s : Square n) (x : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun z => ray (s x) = ray (s z))

def mult (s : Square n) (x : Cell n) := (occ s x).card

lemma mem_occ {x z : Cell n} : z ∈ occ s x ↔ ray (s x) = ray (s z) := by
  classical
  simp [occ]

lemma self_occ (s : Square n) (x : Cell n) : x ∈ occ s x := mem_occ.mpr rfl

lemma mult_pos (s : Square n) (x : Cell n) : 0 < mult s x :=
  card_pos.mpr ⟨x, self_occ s x⟩

lemma occ_eq {x y : Cell n} (he : ray (s x) = ray (s y)) : occ s x = occ s y := by
  ext z
  rw [mem_occ, mem_occ, he]

lemma mult_eq {x y : Cell n} (he : ray (s x) = ray (s y)) : mult s x = mult s y := by
  rw [mult, mult, occ_eq he]

lemma occ_singleton {x : Cell n} (h : mult s x = 1) : occ s x = {x} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  have hx := self_occ s x
  rw [hy, mem_singleton] at hx
  rw [hy, hx]

namespace IsSquare
variable (h : IsSquare s)
include h

lemma mass_congr {x y : Cell n} (he : ray (s x) = ray (s y)) (z : Cell n) :
    mass s x z = mass s y z := by
  obtain ⟨a,_,ha⟩ := (ray_eq_iff _ _).mp he
  have hu := h.unit y
  rw [ha, norm_smul, h.unit, mul_one] at hu
  rw [mass, mass, overlap_symm s x z, overlap_symm s y z]
  simp only [overlap, ha, inner_smul_right, norm_mul, hu, one_mul]

lemma inner_ne_of_occ {x y z : Cell n} (hy : y ∈ occ s x) (hz : z ∈ occ s x) :
    inner ℂ (s y) (s z) ≠ 0 :=
  h.inner_ne_of_ray_eq ((mem_occ.mp hy).symm.trans (mem_occ.mp hz))

lemma occ_rows (x : Cell n) : Set.InjOn Prod.fst (↑(occ s x) : Set (Cell n)) := by
  intro y hy z hz he
  by_contra hn
  exact h.inner_ne_of_occ hy hz (h.along_row hn he)

lemma occ_cols (x : Cell n) : Set.InjOn Prod.snd (↑(occ s x) : Set (Cell n)) := by
  intro y hy z hz he
  by_contra hn
  exact h.inner_ne_of_occ hy hz (h.along_col hn he)

theorem mult_le (x : Cell n) : mult s x ≤ n := by
  have e := card_le_univ ((occ s x).image Prod.fst)
  rw [card_image_of_injOn (h.occ_rows x), Fintype.card_fin] at e
  exact e

end IsSquare

/-- The projections and the total r of Lemma l:mult. -/
def q (v : Family t n) (i : Fin t) (x : Cell n) (j : Coord t) (z : Cell n) : ℝ :=
  ∑ b ∈ occ (v i) x, mass (coord v j) b z

def rMass (v : Family t n) (i : Fin t) (x z : Cell n) : ℝ :=
  ∑ j ∈ competitors i, q v i x j z

def free (v : Family t n) (i : Fin t) (x : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun z => rMass v i x z = 0)

def active (v : Family t n) (i : Fin t) (x : Cell n) : Finset (Cell n) :=
  (univ \ occ (v i) x) \ free v i x

lemma q_nonneg (v : Family t n) (i : Fin t) (x : Cell n) (j : Coord t) (z : Cell n) :
    0 ≤ q v i x j z := sum_nonneg (fun _ _ => mass_nonneg _ _ _)

lemma q_zero_iff {x z : Cell n} {j : Coord t} :
    q v i x j z = 0 ↔ ∀ b ∈ occ (v i) x, mass (coord v j) b z = 0 :=
  sum_eq_zero_iff_of_nonneg (fun _ _ => mass_nonneg _ _ _)

lemma mem_free {x z : Cell n} : z ∈ free v i x ↔ rMass v i x z = 0 := by
  classical
  simp [free]

lemma free_iff {x z : Cell n} : z ∈ free v i x ↔ ∀ j ∈ competitors i, q v i x j z = 0 := by
  rw [mem_free, rMass]
  exact sum_eq_zero_iff_of_nonneg (fun _ _ => q_nonneg _ _ _ _ _)

lemma mem_active {x z : Cell n} :
    z ∈ active v i x ↔ z ∉ occ (v i) x ∧ z ∉ free v i x := by simp [active]

/-- Parseval inside the span of a finite orthonormal system. -/
private lemma projection_sum {A : Type} [Fintype A] {f : A → Space n}
    (ho : Orthonormal ℂ f) (u : Space n) :
    ∑ a, ‖inner ℂ (f a) u‖ ^ 2 =
      ‖(Submodule.span ℂ (Set.range f)).orthogonalProjectionOnto u‖ ^ 2 := by
  let K := Submodule.span ℂ (Set.range f)
  let g : A → K := fun a => ⟨f a,Submodule.subset_span (Set.mem_range_self a)⟩
  have hgo : Orthonormal ℂ g := by
    classical
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp ho
  have e := hgo.linearIndependent.span_eq_top_of_card_eq_finrank'
    (finrank_span_eq_card ho.linearIndependent).symm
  let B := OrthonormalBasis.mk hgo e.ge
  have he := B.sum_sq_norm_inner_right (K.orthogonalProjectionOnto u)
  rw [show ⇑B = g from OrthonormalBasis.coe_mk hgo e.ge] at he
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at he
  exact he

namespace IsFamily
variable (h : IsFamily v)
include h

lemma occ_orthonormal {j : Coord t} (hj : j ∈ competitors i) (x : Cell n) :
    Orthonormal ℂ (fun a : ↥(occ (v i) x) => coord v j a.val) := by
  constructor
  · intro a
    exact h.coord_unit j a.val
  · intro b c hbc
    exact (h.coord_pair (mem_competitors.mp hj).symm).exclusive (mt Subtype.ext hbc)
      ((h.square i).inner_ne_of_occ b.property c.property)

theorem q_eq_projection {j : Coord t} (hj : j ∈ competitors i) (x z : Cell n) :
    q v i x j z =
      ‖(Submodule.span ℂ (Set.range (fun b : ↥(occ (v i) x) =>
        coord v j b.val))).orthogonalProjectionOnto (coord v j z)‖ ^ 2 := by
  rw [q, sum_subtype (occ (v i) x) (fun _ => Iff.rfl)]
  exact projection_sum (h.occ_orthonormal hj x) _

lemma q_le {j : Coord t} (hj : j ∈ competitors i) (x z : Cell n) :
    q v i x j z ≤ 1 := by
  rw [h.q_eq_projection hj]
  have e := (Submodule.span ℂ (Set.range (fun b : ↥(occ (v i) x) =>
    coord v j b.val))).norm_orthogonalProjectionOnto_apply_le (coord v j z)
  rw [h.coord_unit] at e
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr e |>.trans_eq (one_pow _)

lemma q_on {j : Coord t} (hj : j ∈ competitors i) {x z : Cell n} (hz : z ∈ occ (v i) x) :
    q v i x j z = 1 := by
  apply le_antisymm (h.q_le hj x z)
  rw [← h.coord_mass_self j z]
  exact single_le_sum (f := fun b => mass (coord v j) b z) (fun _ _ => mass_nonneg _ _ _) hz

lemma rMass_on {x z : Cell n} (hz : z ∈ occ (v i) x) :
    rMass v i x z = (t : ℝ) + 1 := by
  rw [rMass, sum_congr rfl (fun _ hj => h.q_on hj hz)]
  simp [card_competitors]

lemma free_not_occ {x z : Cell n} (hz : z ∈ free v i x) : z ∉ occ (v i) x := by
  intro e
  have h0 := mem_free.mp hz
  rw [h.rMass_on e] at h0
  linarith only [h0,Nat.cast_nonneg (α := ℝ) t]

lemma free_of_mass {x z : Cell n} (hz : z ∉ occ (v i) x) (hm : mass (v i) x z ≠ 0) :
    z ∈ free v i x := by
  apply free_iff.mpr
  intro j hj
  apply q_zero_iff.mpr
  intro b hb
  have hbz : b ≠ z := fun e => hz (e ▸ hb)
  have he := (h.square i).mass_congr (mem_occ.mp hb) z
  exact h.coord_exclusive (mem_competitors.mp hj).symm hbz (he ▸ hm)

lemma active_mass_zero {x z : Cell n} (hz : z ∈ active v i x) : mass (v i) x z = 0 := by
  obtain ⟨hn,hf⟩ := mem_active.mp hz
  exact not_ne_iff.mp (fun he => hf (h.free_of_mass hn he))

end IsFamily

/-- A lower bound on the number of terms in any expansion on a basis
of entries missing the chosen ray. This covers both rows and columns. -/
def BasisBound (s : Square n) (w : ℕ) : Prop :=
  ∀ (x : Cell n) (f : Fin n → Cell n), IsBasis (fun c => s (f c)) →
    (∀ c, ray (s x) ≠ ray (s (f c))) → w ≤ (basisSupport s x f).card

theorem IsFamily.basis_three (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t) :
    BasisBound (v i) 3 := by
  intro x f hf miss
  have sum := sum_basisSupport (h.square i) x f hf
  have zero : (basisSupport (v i) x f).card ≠ 0 := by
    intro he
    rw [card_eq_zero.mp he, sum_empty] at sum
    exact zero_ne_one sum
  have one : (basisSupport (v i) x f).card ≠ 1 := by
    intro he
    obtain ⟨c,hc⟩ := card_eq_one.mp he
    rw [hc,sum_singleton] at sum
    exact miss c ((mass_one_iff_ray (h.square i).unit x (f c)).mp sum)
  have two := no_two_expansion h small i x f hf
  omega

theorem basis_four_eight {w : Family 4 8} (h : IsFamily w) (i : Fin 4) :
    BasisBound (w i) 4 := by
  intro x f hf miss
  have e : (1 : ℝ) ≤ ((basisSupport (w i) x f).card : ℝ) * (1 / 4) := by
    apply (sum_basisSupport (h.square i) x f hf).symm.trans_le
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c _
    have a := (h.coord_angle (.inl i) x (f c)).resolve_left
      (fun he => miss c ((mass_one_iff_ray (h.square i).unit x (f c)).mp he))
    norm_num at a
    exact a
  exact_mod_cast (show (4 : ℝ) ≤ (basisSupport (w i) x f).card by linarith only [e])

/-- The lower bound w of Proposition p:mult, uniform over every output
and every orthonormal basis of its entries missing the chosen ray. -/
theorem basis_table {w : ℕ} (param :
    (n = 7 ∧ t = 3 ∧ w = 3) ∨ (n = 8 ∧ t = 4 ∧ w = 4) ∨
    (n = 9 ∧ t = 4 ∧ w = 3)) (h : IsFamily v) (i : Fin t) : BasisBound (v i) w := by
  rcases param with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact h.basis_three (by decide) i
  · exact basis_four_eight h i
  · exact h.basis_three (by decide) i

/-- A common lower bound for expansions on rows missing the chosen ray. -/
def RowBound (s : Square n) (w : ℕ) : Prop :=
  ∀ (x : Cell n) (r : Fin n), (∀ c, ray (s x) ≠ ray (s (r,c))) → w ≤ (support s x r).card

theorem IsFamily.row_three (h : IsFamily v) (small : n < 2 * (t + 1)) (i : Fin t) :
    RowBound (v i) 3 :=
  fun x r => h.basis_three small i x (fun c => (r,c)) ((h.square i).row r)

theorem row_four_eight {w : Family 4 8} (h : IsFamily w) (i : Fin 4) :
    RowBound (w i) 4 :=
  fun x r => basis_four_eight h i x (fun c => (r,c)) ((h.square i).row r)

def missingRows (s : Square n) (x : Cell n) : Finset (Fin n) :=
  univ \ (occ s x).image Prod.fst

lemma mem_missingRows {x : Cell n} {r : Fin n} :
    r ∈ missingRows s x ↔ ∀ c, ray (s x) ≠ ray (s (r,c)) := by
  rw [missingRows, mem_sdiff]
  constructor
  · intro hm c hc
    exact hm.2 (mem_image.mpr ⟨(r,c),mem_occ.mpr hc,rfl⟩)
  · intro h
    refine ⟨mem_univ _, ?_⟩
    intro he
    obtain ⟨⟨a,b⟩,hz,ha⟩ := mem_image.mp he
    change a = r at ha
    subst a
    exact h b (mem_occ.mp hz)

lemma IsSquare.missing_card (hs : IsSquare s) (x : Cell n) :
    (missingRows s x).card = n - mult s x := by
  rw [missingRows, card_sdiff_of_subset (subset_univ _),
    card_image_of_injOn (hs.occ_rows x), card_univ, Fintype.card_fin, mult]

def hits (s : Square n) (x : Cell n) (r : Fin n) : Finset (Cell n) :=
  (support s x r).image (Prod.mk r)

lemma mem_hits {x z : Cell n} {r : Fin n} :
    z ∈ hits s x r ↔ z.1 = r ∧ mass s x z ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact ⟨rfl,mass_ne.mpr (mem_support.mp hc)⟩
  · rintro ⟨rfl,he⟩
    exact mem_image.mpr ⟨z.2,mem_support.mpr (mass_ne.mp he),rfl⟩

lemma hits_card (s : Square n) (x : Cell n) (r : Fin n) :
    (hits s x r).card = (support s x r).card := by
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

/-- The union of the supports on all missing rows. -/
def needed (s : Square n) (x : Cell n) : Finset (Cell n) :=
  (missingRows s x).biUnion (hits s x)

lemma mem_needed {x z : Cell n} :
    z ∈ needed s x ↔ z.1 ∈ missingRows s x ∧ mass s x z ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨r,hr,hz⟩ := mem_biUnion.mp hz
    obtain ⟨he,hm⟩ := mem_hits.mp hz
    exact ⟨he.symm ▸ hr, hm⟩
  · rintro ⟨hr,hm⟩
    exact mem_biUnion.mpr ⟨z.1,hr,mem_hits.mpr ⟨rfl,hm⟩⟩

lemma needed_card (s : Square n) (x : Cell n) :
    (needed s x).card = ∑ r ∈ missingRows s x, (support s x r).card := by
  have dis : (↑(missingRows s x) : Set (Fin n)).PairwiseDisjoint (hits s x) := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro z ha hb
    exact hab ((mem_hits.mp ha).1.symm.trans (mem_hits.mp hb).1)
  rw [needed, card_biUnion dis]
  simp only [hits_card]

lemma needed_lower (hs : IsSquare s) {w : ℕ} (hw : RowBound s w) (x : Cell n) :
    w * (n - mult s x) ≤ (needed s x).card := by
  rw [needed_card, ← hs.missing_card x, Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun r hr => hw x r (mem_missingRows.mp hr))

namespace IsFamily
variable (h : IsFamily v)
include h

lemma needed_subset_free (i : Fin t) (x : Cell n) : needed (v i) x ⊆ free v i x := by
  intro z hz
  obtain ⟨hr,hm⟩ := mem_needed.mp hz
  exact h.free_of_mass (fun he => mem_missingRows.mp hr z.2 (mem_occ.mp he)) hm

theorem free_lower (i : Fin t) (x : Cell n) {w : ℕ} (hw : RowBound (v i) w) :
    w * (n - mult (v i) x) ≤ (free v i x).card :=
  (needed_lower (h.square i) hw x).trans (card_le_card (h.needed_subset_free i x))

lemma free_subset (i : Fin t) (x : Cell n) : free v i x ⊆ univ \ occ (v i) x :=
  fun _ hz => mem_sdiff.mpr ⟨mem_univ _,h.free_not_occ hz⟩

lemma partition_card (i : Fin t) (x : Cell n) :
    (active v i x).card + (free v i x).card + mult (v i) x = n ^ 2 := by
  rw [active, card_sdiff_add_card_eq_card (h.free_subset i x), mult,
    card_sdiff_add_card_eq_card (subset_univ _)]
  simp [Cell, sq]

lemma sum_active (i : Fin t) (x : Cell n) (f : Cell n → ℝ)
    (hon : ∀ z ∈ occ (v i) x, f z = 1) (hoff : ∀ z ∈ free v i x, f z = 0) :
    ∑ z ∈ active v i x, f z = (∑ z, f z) - mult (v i) x := by
  rw [active, sum_sdiff_eq_sub (h.free_subset i x), sum_eq_zero hoff, sub_zero,
    sum_sdiff_eq_sub (subset_univ _), sum_congr rfl hon]
  simp [mult]

lemma sum_q {j : Coord t} (hj : j ∈ competitors i) (x : Cell n) :
    ∑ z ∈ active v i x, q v i x j z = ((n : ℝ) - 1) * mult (v i) x := by
  rw [h.sum_active i x (q v i x j) (fun _ hz => h.q_on hj hz)
    (fun _ hz => free_iff.mp hz j hj)]
  simp only [q]
  rw [sum_comm]
  simp only [h.coord_total, sum_const, nsmul_eq_mul, mult]
  ring

lemma sum_q_mul {j k : Coord t} (hj : j ∈ competitors i) (hk : k ∈ competitors i)
    (hne : j ≠ k) (x : Cell n) :
    ∑ z ∈ active v i x, q v i x j z * q v i x k z =
      (mult (v i) x : ℝ) ^ 2 - mult (v i) x := by
  rw [h.sum_active i x (fun z => q v i x j z * q v i x k z)
    (fun _ hz => by rw [h.q_on hj hz,h.q_on hk hz,one_mul])
    (fun _ hz => by rw [free_iff.mp hz j hj, zero_mul])]
  simp only [q, sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Cell n))) (t := occ (v i) x)]
  simp only [h.coord_joint hne, sum_const, nsmul_eq_mul, mult]
  ring

end IsFamily

end Nonclassical
