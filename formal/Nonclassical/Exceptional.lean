module

public import Nonclassical.Numbers
public import Nonclassical.ZeroSum

/-!
# Excluding multiplicity three at order nine

A partial ray gives a nonzero overlap with a cell outside its occurrences.
Expanding that cell on the original row gives an orthogonal partner with
a common nonzero coefficient. In the equality case the support bound for
this pair conflicts with the three disjoint sets of contributing cells.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i : Fin t}

namespace IsFamily
variable (h : IsFamily v)
include h

lemma active_of_row {x y : Cell n} (i : Fin t) (hn : x ≠ y) (hr : x.1 = y.1) :
    y ∈ active v i x := by
  apply mem_active.mpr
  constructor
  · intro hy
    exact hn ((h.square i).occ_rows x (self_occ _ _) hy hr)
  · intro hy
    have hj : Sum.inr true ∈ competitors i := mem_competitors.mpr (by simp)
    have e := q_zero_iff.mp (free_iff.mp hy _ hj) x (self_occ _ _)
    simp [coord_row_mass,hr] at e

/-- An orthogonal pair can have common support only on R. -/
lemma shared_subset {x y : Cell n} (ho : inner ℂ (v i x) (v i y) = 0) :
    shared (v i) x y ⊆ free v i x := by
  intro z hz
  obtain ⟨a,b⟩ := mem_shared.mp hz
  apply h.free_of_mass _ a
  intro he
  apply b
  rw [mass_symm, ← (h.square i).mass_congr (mem_occ.mp he) y]
  simp [mass, overlap, ho]

/-- A partial multiplicity gives a partner in the original row for which F
is nonzero. This only uses one nonzero entry on one missing row. -/
lemma partial_partner (i : Fin t) (x : Cell n) (hm : mult (v i) x < n) :
    ∃ y ∈ active v i x, inner ℂ (v i x) (v i y) = 0 ∧ (shared (v i) x y).Nonempty := by
  have hs := h.square i
  have someRow : 0 < (missingRows (v i) x).card := by rw [hs.missing_card]; omega
  obtain ⟨r,hr⟩ := card_pos.mp someRow
  obtain ⟨c,hc⟩ := hs.support_nonempty x r
  let z := (r,c)
  have miss : ray (v i x) ≠ ray (v i z) := mem_missingRows.mp hr c
  have hit : mass (v i) x z ≠ 0 := mass_ne.mpr (mem_support.mp hc)
  have extra : ∃ d : Fin n, d ≠ x.2 ∧ mass (v i) z (x.1,d) ≠ 0 := by
    by_contra no
    have sum := hs.row_mass z x.1
    rw [sum_eq_single_of_mem x.2 (mem_univ _)] at sum
    · exact miss ((mass_one_iff_ray hs.unit z x).mp sum).symm
    · exact fun d _ hd => not_ne_iff.mp (fun e => no ⟨d,hd,e⟩)
  obtain ⟨d,hd,hdz⟩ := extra
  have ne : x ≠ (x.1,d) := fun e => hd (congrArg Prod.snd e.symm)
  exact ⟨(x.1,d), h.active_of_row i ne rfl, hs.along_row ne rfl, z,
    mem_shared.mpr ⟨hit, (mass_symm _ _ _).trans_ne hdz⟩⟩

end IsFamily

namespace Nine
variable {v : Family 4 9} {i : Fin 4} {x y : Cell 9}

def zeros (v : Family 4 9) (i : Fin 4) (x y : Cell 9) : Finset (Coord 4) := by
  classical
  exact (competitors i).filter (fun j => q v i x j y = 0)

lemma mem_zeros {j : Coord 4} :
    j ∈ zeros v i x y ↔ j ∈ competitors i ∧ q v i x j y = 0 := by
  classical
  simp [zeros]

lemma zeros_card (h : IsFamily v) (hm : mult (v i) x = 3) (hy : y ∈ active v i x) :
    (zeros v i x y).card = 3 := by
  classical
  obtain ⟨_,binary,total⟩ := equality_case h i x hm
  have e : ∑ j ∈ competitors i, (if q v i x j y = 0 then (1 : ℝ) else 0) =
      ∑ j ∈ competitors i, (1 - q v i x j y) := by
    apply sum_congr rfl
    intro j hj
    rcases binary j hj y with hj | hj <;> simp [hj]
  rw [sum_boole, sum_sub_distrib, sum_const, card_competitors, nsmul_eq_mul] at e
  change ((zeros v i x y).card : ℝ) = _ - rMass v i x y at e
  rw [total y hy] at e
  norm_num at e
  exact_mod_cast e

def term (v : Family 4 9) (i : Fin 4) (x y : Cell 9) (j : Coord 4) (z : Cell 9) :=
  mass (v i) x z * mass (coord v j) y z

def contrib (v : Family 4 9) (i : Fin 4) (x y : Cell 9) (j : Coord 4) :
    Finset (Cell 9) := by
  classical
  exact (free v i x).filter (fun z => term v i x y j z ≠ 0)

lemma mem_contrib {j : Coord 4} {z : Cell 9} :
    z ∈ contrib v i x y j ↔ z ∈ free v i x ∧ mass (v i) x z ≠ 0 ∧
      mass (coord v j) y z ≠ 0 := by
  classical
  simp [contrib, term]

/-- Equation (three) on its nonzero summands. -/
lemma sum_contrib (h : IsFamily v) {j : Coord 4} (hj : j ∈ zeros v i x y) :
    ∑ z ∈ contrib v i x y j, term v i x y j z = 1 := by
  classical
  obtain ⟨hd,hq⟩ := mem_zeros.mp hj
  rw [contrib, sum_filter_of_ne (fun _ _ hn => hn)]
  have sum : ∑ z, term v i x y j z = 1 :=
    h.coord_joint (mem_competitors.mp hd).symm x y
  rw [← sum]
  apply sum_subset (subset_univ _)
  intro z _ hf
  by_cases hs : z ∈ occ (v i) x
  · rw [term, mass_symm (coord v j) y z, q_zero_iff.mp hq z hs, mul_zero]
  · have zero := h.active_mass_zero (mem_active.mpr ⟨hs,hf⟩)
    rw [term, zero, zero_mul]

private lemma factors {a b c d : ℝ} (ha : a ≤ 9 / 16) (hc : c ≤ 9 / 16)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (bu : b = 1 ∨ b ≤ 9 / 16) (du : d = 1 ∨ d ≤ 9 / 16)
    (he : a * b + c * d = 1) : b = 1 ∧ d = 1 := by
  have le : 1 ≤ 9 / 16 * b + 9 / 16 * d := he ▸
    add_le_add (mul_le_mul_of_nonneg_right ha hb) (mul_le_mul_of_nonneg_right hc hd)
  rcases bu with rfl | bu <;> rcases du with rfl | du
  · exact ⟨rfl,rfl⟩
  all_goals linarith

lemma contrib_three (h : IsFamily v) {j : Coord 4} (hj : j ∈ zeros v i x y) :
    3 ≤ (contrib v i x y j).card := by
  have sum := sum_contrib h hj
  have small (z) (hz : z ∈ contrib v i x y j) : mass (v i) x z ≤ 9 / 16 := by
    have ne := h.free_not_occ (mem_contrib.mp hz).1
    exact (mass_alt h (.inl i) x z).resolve_left
      (fun he => ne (mem_occ.mpr ((mass_one_iff_ray (h.square i).unit x z).mp he)))
  have two : 2 ≤ (contrib v i x y j).card := by
    have low : (1 : ℝ) ≤ ((contrib v i x y j).card : ℝ) * (9 / 16) := by
      rw [← sum, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro z hz
      exact (mul_le_of_le_one_right (mass_nonneg _ _ _) (h.coord_mass_le j y z)).trans (small z hz)
    by_contra! less
    have le : ((contrib v i x y j).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (contrib v i x y j).card ≤ 1 by omega)
    linarith only [low,le]
  by_contra! less
  obtain ⟨z,w,ne,e⟩ := card_eq_two.mp (show (contrib v i x y j).card = 2 by omega)
  have hz : z ∈ contrib v i x y j := by rw [e]; simp
  have hw : w ∈ contrib v i x y j := by rw [e]; simp
  rw [e,sum_pair ne,term,term] at sum
  obtain ⟨a,b⟩ := factors (small z hz) (small w hw) (mass_nonneg _ _ _) (mass_nonneg _ _ _)
    (mass_alt h j y z) (mass_alt h j y w) sum
  have rayZ := (mass_one_iff_ray (h.coord_unit j) y z).mp a
  have rayW := (mass_one_iff_ray (h.coord_unit j) y w).mp b
  have one := (mass_one_iff_ray (h.coord_unit j) z w).mpr (rayZ.symm.trans rayW)
  have zero : mass (v i) z w = 0 :=
    h.coord_exclusive (mem_competitors.mp (mem_zeros.mp hj).1) ne (one.trans_ne one_ne_zero)
  have ho : inner ℂ (v i z) (v i w) = 0 := not_ne_iff.mp (fun hn => mass_ne.mpr hn zero)
  rw [a,b,mul_one,mul_one] at sum
  exact no_two_mass h (by decide) i ho (mem_contrib.mp hz).2.1 (mem_contrib.mp hw).2.1 sum

/-- Different competitors use disjoint cells, and none of these cells
can have a nonzero value of F. -/
lemma count (h : IsFamily v) (hy : y ∈ active v i x)
    (ho : inner ℂ (v i x) (v i y) = 0) :
    (shared (v i) x y).card + (zeros v i x y).card * 3 ≤ (free v i x).card := by
  let J := zeros v i x y
  let C := contrib v i x y
  have diff {z} (hz : z ∈ free v i x) : y ≠ z :=
    fun e => (mem_active.mp hy).2 (e.symm ▸ hz)
  have dis : (↑J : Set (Coord 4)).PairwiseDisjoint C := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,_,b⟩ := mem_contrib.mp hz
    exact (mem_contrib.mp hw).2.2 (h.coord_exclusive hjk (diff a) b)
  have disF : Disjoint (shared (v i) x y) (J.biUnion C) := by
    apply disjoint_left.mpr
    intro z hz hc
    obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hc
    obtain ⟨a,_,b⟩ := mem_contrib.mp hc
    exact (mem_shared.mp hz).2
      (h.coord_exclusive (mem_competitors.mp (mem_zeros.mp hj).1) (diff a) b)
  have sub : shared (v i) x y ∪ J.biUnion C ⊆ free v i x := by
    apply union_subset (h.shared_subset ho)
    intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact (mem_contrib.mp hj).1
  have e := card_le_card sub
  rw [card_union_of_disjoint disF, card_biUnion dis] at e
  apply le_trans _ e
  apply Nat.add_le_add_left
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun _ hj => contrib_three h hj)

theorem no_three (h : IsFamily v) (i : Fin 4) (x : Cell 9) : mult (v i) x ≠ 3 := by
  intro hm
  obtain ⟨y,hy,ho,hne⟩ := h.partial_partner i x (by omega)
  have e := count h hy ho
  rw [zeros_card h hm hy, (equality_case h i x hm).1] at e
  have lower := shared_lower h ho hne
  omega

end Nine

theorem multiplicity_nine {v : Family 4 9} (h : IsFamily v) (i : Fin 4) (x : Cell 9) :
    mult (v i) x = 1 ∨ mult (v i) x = 9 := by
  rcases Nine.alternatives h i x with e | e | e
  · exact Or.inl e
  · exact False.elim (Nine.no_three h i x e)
  · exact Or.inr e

end Nonclassical
