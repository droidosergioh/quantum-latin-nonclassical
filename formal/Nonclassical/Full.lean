module

public import Nonclassical.Occurrences

/-!
# Full transversals and the remaining mass

A full ray is counted once as a complex line, regardless of the phases of its
occurrences. Its cells give a transversal and a basis for every competitor.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {s : Square n} {i : Fin t}

/-- All cells whose ray occurs n times in this square. -/
def fullCells (s : Square n) : Finset (Cell n) :=
  univ.filter (fun z => mult s z = n)

/-- Distinct complex lines occurring n times, counted in this square alone. -/
def fullRays (s : Square n) : Finset (Submodule ℂ (Space n)) := by
  classical
  exact (fullCells s).image (fun z => ray (s z))

def fullCols (s : Square n) (r : Fin n) : Finset (Fin n) :=
  univ.filter (fun c => mult s (r,c) = n)

lemma mem_fullCells {x : Cell n} : x ∈ fullCells s ↔ mult s x = n := by simp [fullCells]

lemma mem_fullRays {U : Submodule ℂ (Space n)} :
    U ∈ fullRays s ↔ ∃ z, mult s z = n ∧ ray (s z) = U := by
  classical
  simp [fullRays, mem_fullCells]

lemma mem_fullCols {r c : Fin n} : c ∈ fullCols s r ↔ mult s (r,c) = n := by simp [fullCols]

lemma missing_of_single {x : Cell n} (hx : mult s x = 1) {r : Fin n} (hr : r ≠ x.1) :
    r ∈ missingRows s x := by
  apply mem_missingRows.mpr
  intro c he
  have hc : (r,c) ∈ occ s x := mem_occ.mpr he
  rw [occ_singleton hx, mem_singleton] at hc
  exact hr (congrArg Prod.fst hc)

namespace IsSquare

variable (hs : IsSquare s)
include hs

lemma row_ray_injective (r : Fin n) : Function.Injective (fun c => ray (s (r,c))) := by
  intro c d h
  by_contra hn
  exact hs.inner_ne_of_ray_eq h (hs.along_row (fun e => hn (congrArg Prod.snd e)) rfl)

lemma full_visits {y : Cell n} (hy : mult s y = n) (r : Fin n) :
    ∃ c, ray (s y) = ray (s (r,c)) := by
  by_contra! h
  have hp := card_pos.mpr (show (missingRows s y).Nonempty from ⟨r, mem_missingRows.mpr h⟩)
  rw [hs.missing_card, hy, Nat.sub_self] at hp
  exact (lt_irrefl _ hp)

/-- Every full ray visits every grid row and column exactly once. -/
theorem full_transversal {y : Cell n} (hy : mult s y = n) :
    (∀ r, ∃! c, ray (s y) = ray (s (r,c))) ∧ (∀ c, ∃! r, ray (s y) = ray (s (r,c))) := by
  constructor
  · intro r
    obtain ⟨c,hc⟩ := hs.full_visits hy r
    exact ⟨c,hc,fun d hd => hs.row_ray_injective r (hd.symm.trans hc)⟩
  · intro c
    have hc : c ∈ (occ s y).image Prod.snd := by
      have e : (occ s y).image Prod.snd = univ := by
        apply eq_univ_of_card
        rw [card_image_of_injOn (hs.occ_cols y), Fintype.card_fin]
        exact hy
      rw [e]
      exact mem_univ _
    obtain ⟨⟨r,d⟩,hr,hd⟩ := mem_image.mp hc
    change d = c at hd
    subst d
    refine ⟨r, mem_occ.mp hr, ?_⟩
    intro a ha
    exact congrArg Prod.fst (hs.occ_cols y (mem_occ.mpr ha) hr rfl)

lemma fullRays_card (r : Fin n) : (fullRays s).card = (fullCols s r).card := by
  classical
  have e : fullRays s = (fullCols s r).image (fun c => ray (s (r,c))) := by
    ext U
    rw [mem_fullRays, mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨c,hc⟩ := hs.full_visits hz r
      exact ⟨c,mem_fullCols.mpr ((mult_eq hc).symm.trans hz),hc.symm⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(r,c),mem_fullCols.mp hc,rfl⟩
  rw [e, card_image_of_injective _ (hs.row_ray_injective r)]

lemma fullCells_eq (r : Fin n) :
    fullCells s = (fullCols s r).biUnion (fun c => occ s (r,c)) := by
  ext z
  rw [mem_fullCells,mem_biUnion]
  constructor
  · intro hz
    obtain ⟨c,hc⟩ := hs.full_visits hz r
    exact ⟨c,mem_fullCols.mpr ((mult_eq hc).symm.trans hz),mem_occ.mpr hc.symm⟩
  · rintro ⟨c,hc,he⟩
    exact (mult_eq (mem_occ.mp he)).symm.trans (mem_fullCols.mp hc)

lemma full_disjoint (r : Fin n) :
    (↑(fullCols s r) : Set (Fin n)).PairwiseDisjoint (fun c => occ s (r,c)) := by
  intro c _ d _ hcd
  apply disjoint_left.mpr
  intro z hc hd
  exact hcd (hs.row_ray_injective r ((mem_occ.mp hc).trans (mem_occ.mp hd).symm))

/-- A full ray is orthogonal to every different ray of the square,
including every other full ray. -/
theorem full_orthogonal {x z : Cell n} (hne : ray (s x) ≠ ray (s z)) (hz : mult s z = n) :
    inner ℂ (s x) (s z) = 0 := by
  obtain ⟨c,hc⟩ := hs.full_visits hz x.1
  have diff : (x.1,c) ≠ x := fun e => hne (e ▸ hc.symm)
  have zero : mass s x z = 0 := by
    rw [mass_symm, hs.mass_congr hc]
    simp [mass, overlap, hs.along_row diff rfl]
  exact not_ne_iff.mp (fun hn => mass_ne.mpr hn zero)

lemma full_zero {x z : Cell n} (hx : mult s x < n) (hz : mult s z = n) :
    mass s x z = 0 := by
  have hn : ray (s x) ≠ ray (s z) := fun e => hx.ne ((mult_eq e).trans hz)
  simp [mass, overlap, hs.full_orthogonal hn hz]

lemma single_of_nonclassical (hm : ∀ x, mult s x = 1 ∨ mult s x = n)
    (hnc : IsNonclassical s) : ∃ x, mult s x = 1 ∧ mult s x < n := by
  obtain ⟨x,r,hr⟩ := (nonclassical_iff_missing s).mp hnc
  have hne : mult s x ≠ n := fun h => (hs.full_visits h r).elim hr
  exact ⟨x, (hm x).resolve_right hne, lt_of_le_of_ne (hs.mult_le x) hne⟩

end IsSquare

/-- The nonnegative quantity 1 - a_x(z) for z ≠ x. -/
def slack (v : Family t n) (i : Fin t) (x z : Cell n) : ℝ := 1 - otherMass v i x z

namespace IsFamily
variable (h : IsFamily v)
include h

theorem full_basis {j : Coord t} (hj : j ∈ competitors i) {y : Cell n}
    (hy : mult (v i) y = n) :
    IsBasis (fun b : ↥(occ (v i) y) => coord v j b.val) := by
  have on := h.occ_orthonormal hj y
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simpa [Space, mult] using hy)
  exact ⟨OrthonormalBasis.mk on full.ge, OrthonormalBasis.coe_mk on full.ge⟩

lemma full_mass {j : Coord t} (hj : j ∈ competitors i) {y : Cell n}
    (hy : mult (v i) y = n) (x : Cell n) :
    ∑ z ∈ occ (v i) y, mass (coord v j) x z = 1 := by
  obtain ⟨B,hB⟩ := h.full_basis hj hy
  rw [sum_subtype (occ (v i) y) (fun _ => Iff.rfl)]
  simpa only [mass, overlap, hB, h.coord_unit, one_pow] using
    B.sum_sq_norm_inner_left (coord v j x)

lemma slack_transversal {y : Cell n} (hy : mult (v i) y = n) (x : Cell n) :
    ∑ z ∈ occ (v i) y, slack v i x z = (n : ℝ) - t - 1 := by
  simp only [slack, sum_sub_distrib, ← sum_coord_mass]
  rw [sum_comm, sum_congr rfl (fun j hj => h.full_mass hj hy x)]
  change (occ (v i) y).card = n at hy
  simp [hy, card_competitors]
  ring

lemma slack_full (i : Fin t) (x : Cell n) :
    ∑ z ∈ fullCells (v i), slack v i x z =
    ((fullRays (v i)).card : ℝ) * ((n : ℝ) - t - 1) := by
  rw [(h.square i).fullCells_eq x.1, sum_biUnion ((h.square i).full_disjoint x.1),
    (h.square i).fullRays_card x.1]
  rw [sum_congr rfl (fun _ hc => h.slack_transversal (mem_fullCols.mp hc) x),
    sum_const, nsmul_eq_mul]

lemma slack_total (i : Fin t) (x : Cell n) :
    ∑ z ∈ univ.erase x, slack v i x z = ((n : ℝ) - 1) * (n - (t : ℝ)) := by
  rw [sum_erase_eq_sub (mem_univ _), slack, h.otherMass_self]
  simp only [slack, sum_sub_distrib, ← sum_coord_mass]
  rw [sum_comm]
  simp [h.coord_total, card_competitors, Cell]
  ring

lemma slack_needed (i : Fin t) (x : Cell n) :
    ∑ z ∈ needed (v i) x, slack v i x z = ((needed (v i) x).card : ℝ) := by
  have e (z : Cell n) (hz : z ∈ needed (v i) x) : slack v i x z = 1 := by
    obtain ⟨hr,hm⟩ := mem_needed.mp hz
    have hne : x ≠ z := by
      rintro rfl
      exact mem_missingRows.mp hr x.2 rfl
    rw [slack, h.otherMass_zero i hne (mass_ne.mp hm), sub_zero]
  rw [sum_congr rfl e]
  simp

/-- Full rays and nonzero coefficients on missing rows use disjoint cells. -/
theorem full_cost {x : Cell n} (hx : mult (v i) x < n) :
    ((fullRays (v i)).card : ℝ) * ((n : ℝ) - t - 1) + (needed (v i) x).card ≤
    ((n : ℝ) - 1) * (n - (t : ℝ)) := by
  have dis : Disjoint (fullCells (v i)) (needed (v i) x) := by
    apply disjoint_left.mpr
    intro z hz hneed
    exact (mem_needed.mp hneed).2 ((h.square i).full_zero hx (mem_fullCells.mp hz))
  have sub : fullCells (v i) ∪ needed (v i) x ⊆ univ.erase x := by
    intro z hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hz with he|he
    · exact hx.ne (mem_fullCells.mp he)
    · exact mem_missingRows.mp (mem_needed.mp he).1 z.2 rfl
  have le := sum_le_sum_of_subset_of_nonneg (f := slack v i x) sub
    (fun z hz _ => sub_nonneg.mpr (h.otherMass_le i (mem_erase.mp hz).1.symm))
  rw [sum_union dis, h.slack_full, h.slack_needed, h.slack_total] at le
  exact le

theorem full_bound (i : Fin t) (hm : ∀ x, mult (v i) x = 1 ∨ mult (v i) x = n)
    (hnc : IsNonclassical (v i)) {w : ℕ} (hw : RowBound (v i) w) :
    ((fullRays (v i)).card : ℝ) * ((n : ℝ) - t - 1) + ((n : ℝ) - 1) * w ≤
      ((n : ℝ) - 1) * (n - (t : ℝ)) := by
  obtain ⟨x,hx,hlt⟩ := (h.square i).single_of_nonclassical hm hnc
  have lo := needed_lower (h.square i) hw x
  rw [hx, Nat.mul_comm] at lo
  have hn : 1 ≤ n := hx ▸ hlt.le
  have le : (((n - 1) * w : ℕ) : ℝ) ≤ (needed (v i) x).card := by exact_mod_cast lo
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at le
  exact (add_le_add_right le _).trans (h.full_cost hlt)

end IsFamily

end Nonclassical
