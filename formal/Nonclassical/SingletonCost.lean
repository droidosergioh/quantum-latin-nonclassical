module

public import Nonclassical.Multiplicity

/-!
# Counting singleton outputs at a cell

Each comparison with a different grid row packs the supports into the
columns other than the cell's column. Equality also determines the
individual support sizes and gives a partition of the available columns.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i j : Fin t} {x : Cell n}

/-- The outputs in which the ray at x occurs only once. -/
def singles (v : Family t n) (x : Cell n) : Finset (Fin t) :=
  univ.filter (fun i => mult (v i) x = 1)

lemma mem_singles : i ∈ singles v x ↔ mult (v i) x = 1 := by simp [singles]

def charge (v : Family t n) (x : Cell n) (w : ℕ) (i : Fin t) : ℕ :=
  1 + (if i ∈ singles v x then 1 else 0) * (w - 1)

lemma total_charge (v : Family t n) (x : Cell n) (w : ℕ) :
    ∑ i, charge v x w i = t + (singles v x).card * (w - 1) := by
  simp only [charge,sum_add_distrib,← sum_mul,sum_boole,filter_mem_eq_inter]
  simp

lemma pair_of_singles (ne : i ≠ j) (hi : mult (v i) x = 1) (hj : mult (v j) x = 1) :
    2 ≤ (singles v x).card := by
  have sub : ({i,j} : Finset _) ⊆ singles v x :=
    insert_subset (mem_singles.mpr hi) (singleton_subset_iff.mpr (mem_singles.mpr hj))
  exact (card_pair ne).symm.trans_le (card_le_card sub)

namespace IsFamily
variable (h : IsFamily v)
include h

lemma packing (x : Cell n) {r : Fin n} (hr : r ≠ x.1) :
    let S := fun i => support (v i) x r
    (univ.biUnion S ⊆ univ.erase x.2) ∧ (univ.biUnion S).card = ∑ i, (S i).card := by
  intro S
  have diff (c : Fin n) : x ≠ (r,c) := fun e => hr (congrArg Prod.fst e.symm)
  constructor
  · intro c hc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    exact mem_erase.mpr ⟨fun e => mem_support.mp hi
      ((h.square i).along_col (diff c) e.symm),mem_univ _⟩
  · apply card_biUnion
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro c hi hj
    exact mem_support.mp hj ((h.pair i j ne).exclusive (diff c) (mem_support.mp hi))

lemma charge_le {w : ℕ} (hw : ∀ i, RowBound (v i) w) (x : Cell n) {r : Fin n}
    (hr : r ≠ x.1) (i : Fin t) : charge v x w i ≤ (support (v i) x r).card := by
  have pos := card_pos.mpr ((h.square i).support_nonempty x r)
  by_cases hi : i ∈ singles v x
  · have le := hw i x r (mem_missingRows.mp (missing_of_single (mem_singles.mp hi) hr))
    rw [charge,ite_eq_left hi,one_mul]
    omega
  · rw [charge,ite_eq_right hi,zero_mul,add_zero]
    exact pos

/-- Equation (cost). A second row is needed, hence n > 1. -/
theorem singleton_cost (hn : 1 < n) {w : ℕ} (hw : ∀ i, RowBound (v i) w) (x : Cell n) :
    t + (singles v x).card * (w - 1) ≤ n - 1 := by
  have e : 0 < (univ.erase x.1).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := card_pos.mp e
  have ne := (mem_erase.mp hr).1
  obtain ⟨sub,card⟩ := h.packing x ne
  have le := card_le_card sub
  rw [card,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  rw [← total_charge]
  exact (sum_le_sum (fun i _ => h.charge_le hw x ne i)).trans le

theorem tight_packing {w : ℕ} (hw : ∀ i, RowBound (v i) w) (x : Cell n)
    (tight : t + (singles v x).card * (w - 1) = n - 1) {r : Fin n} (hr : r ≠ x.1) :
    (∀ i, (support (v i) x r).card = charge v x w i) ∧
    (∀ c, c ≠ x.2 → ∃! i, c ∈ support (v i) x r) := by
  let S := fun i => support (v i) x r
  obtain ⟨sub,count⟩ := h.packing x hr
  have bound : ∀ i ∈ (univ : Finset (Fin t)), charge v x w i ≤ (S i).card :=
    fun i _ => h.charge_le hw x hr i
  have card : (univ.erase x.2).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have eq : univ.biUnion S = univ.erase x.2 := by
    apply eq_of_subset_of_card_le sub
    rw [card,← tight,← total_charge,count]
    exact sum_le_sum bound
  have total : ∑ i, charge v x w i = ∑ i, (S i).card := by
    rw [total_charge,tight,← card,← eq,count]
  refine ⟨fun i => ((sum_eq_sum_iff_of_le bound).mp total i (mem_univ _)).symm,?_⟩
  intro c hc
  have mem : c ∈ univ.biUnion S := by rw [eq]; exact mem_erase.mpr ⟨hc,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra ne
  exact mem_support.mp hi ((h.pair j i ne).exclusive
    (fun e => hr (congrArg Prod.fst e.symm)) (mem_support.mp hj))

end IsFamily

/-- Positions on the specified grid row outside both outputs' full rays. -/
def jointCols (v : Family t n) (i j : Fin t) (r : Fin n) : Finset (Fin n) :=
  univ \ (fullCols (v i) r ∪ fullCols (v j) r)

lemma mem_jointCols {r c : Fin n} :
    c ∈ jointCols v i j r ↔ mult (v i) (r,c) ≠ n ∧ mult (v j) (r,c) ≠ n := by
  simp [jointCols,mem_fullCols]

lemma IsFamily.joint_card (h : IsFamily v) (i j : Fin t) (r : Fin n) :
    (jointCols v i j r).card + (fullRays (v i)).card + (fullRays (v j)).card =
      n + (fullCols (v i) r ∩ fullCols (v j) r).card := by
  have count := card_union_add_card_inter (fullCols (v i) r) (fullCols (v j) r)
  have size := card_sdiff_add_card_eq_card (subset_univ (fullCols (v i) r ∪ fullCols (v j) r))
  rw [card_univ,Fintype.card_fin] at size
  rw [(h.square i).fullRays_card r,(h.square j).fullRays_card r,jointCols]
  omega

theorem reduce_seven {v : Family 3 7} (h : IsFamily v) {i j : Fin 3}
    (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) : i = j := by
  by_contra ne
  have ci := full_seven h i hi
  have cj := full_seven h j hj
  have card := h.joint_card i j 0
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (jointCols v i j 0).card by omega)
  obtain ⟨a,b⟩ := mem_jointCols.mp hc
  have two := pair_of_singles ne ((multiplicity_seven h i (0,c)).resolve_right a)
    ((multiplicity_seven h j (0,c)).resolve_right b)
  have le := h.singleton_cost (by decide) (h.row_three (by decide)) (0,c)
  omega

theorem reduce_eight {v : Family 4 8} (h : IsFamily v) {i j : Fin 4}
    (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) : i = j := by
  by_contra ne
  have ci := full_eight h i hi
  have cj := full_eight h j hj
  have card := h.joint_card i j 0
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (jointCols v i j 0).card by omega)
  obtain ⟨a,b⟩ := mem_jointCols.mp hc
  have two := pair_of_singles ne ((multiplicity_eight h i (0,c)).resolve_right a)
    ((multiplicity_eight h j (0,c)).resolve_right b)
  have le := h.singleton_cost (by decide) (row_four_eight h) (0,c)
  omega

end Nonclassical
