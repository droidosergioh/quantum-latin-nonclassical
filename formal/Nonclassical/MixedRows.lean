module

public import Nonclassical.DuplicateTriples

/-! # Triple supports, the rows meeting them, and the rows disjoint from them -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
  {H K : Finset ι} {x y z a b : ι}

def triples (M : Matrix ι ι ℂ) (H : Finset ι) := H.filter (fun x => (row M x).card = 3)

structure Large (H K : Finset ι) : Prop where
  lower : 6 ≤ H.card
  upper : H.card ≤ 7
  size : H.card = K.card

namespace Window
variable (h : Window M H K)
include h

lemma component_sub (hx : x ∈ H) : component M x ⊆ H := by
  intro z hz
  obtain ⟨a,ha⟩ := mem_component.mp hz
  exact h.cols a (h.rows x hx (mem_inter.mp ha).1) (transpose.mp (mem_inter.mp ha).2)

/-- A triple column set is touched by at most five rows. -/
lemma touched (hx : x ∈ H) (size : (row M x).card = 3) : (component M x).card ≤ 5 := by
  have xx : x ∈ component M x := mem_component.mpr (by rw [inter_self,← card_pos,size]; decide)
  have e := incidences M (component M x) (row M x)
  have up : ∑ a ∈ row M x, (component M x ∩ col M a).card ≤ ∑ _a ∈ row M x, 4 :=
    sum_le_sum (fun a ha => (card_le_card inter_subset_right).trans (h.uc _ (h.rows _ hx ha)))
  rw [← e,← sum_erase_add _ _ xx,inter_self,size,sum_const,Nat.nsmul_eq_mul,size] at up
  have low : ∑ _z ∈ (component M x).erase x, 2 ≤
      ∑ z ∈ (component M x).erase x, (row M x ∩ row M z).card := by
    apply sum_le_sum
    intro z hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨a,ha⟩ := mem_component.mp hz
    exact at_least_two h.unitary zx.symm (mem_inter.mp ha).1 (mem_inter.mp ha).2
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xx] at low
  omega

lemma avoid (hx : x ∈ H) (size : (row M x).card = 3) :
    H.card-5 ≤ (H \ component M x).card := by
  rw [card_sdiff_of_subset (h.component_sub hx)]
  exact Nat.sub_le_sub_left (h.touched hx size) _

lemma inside (hz : z ∈ H \ component M x) : row M z ⊆ K \ row M x := by
  obtain ⟨zh,no⟩ := mem_sdiff.mp hz
  intro a ha
  exact mem_sdiff.mpr ⟨h.rows z zh ha,fun e => no (mem_component.mpr ⟨a,mem_inter.mpr ⟨e,ha⟩⟩)⟩

/-- If just one letter is used outside I, every row avoiding I must also
avoid this letter. There is too little room for their distinct supports. -/
lemma not_one_outside (large : Large H K) (hx : x ∈ H) (size : (row M x).card = 3)
    (hy : y ∈ H) : (row M y \ row M x).card ≠ 1 := by
  intro one
  obtain ⟨a,ea⟩ := card_eq_one.mp one
  have ha := mem_sdiff.mp (show a ∈ row M y \ row M x by rw [ea]; simp)
  let J := (K \ row M x).erase a
  have card : J.card = H.card-4 := by
    unfold J
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨h.rows y hy ha.1,ha.2⟩),
      card_sdiff_of_subset (h.rows x hx),size,← large.size]
    omega
  have all (z) (hz : z ∈ H \ component M x) : row M z = J := by
    have sub := h.inside hz
    have avoid : a ∉ row M z := by
      intro za
      have yz : y ≠ z := by
        rintro rfl
        have one' : row M y ⊆ {a} := by
          intro b hb
          rw [← ea]
          exact mem_sdiff.mpr ⟨hb,(mem_sdiff.mp (sub hb)).2⟩
        have le := card_le_card one'
        rw [card_singleton] at le
        have low := h.lr y hy
        omega
      have eq : row M y ∩ row M z = {a} := by
        apply Subset.antisymm
        · intro b hb
          rw [← ea]
          exact mem_sdiff.mpr ⟨(mem_inter.mp hb).1,(mem_sdiff.mp (sub (mem_inter.mp hb).2)).2⟩
        · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨ha.1,za⟩)
      exact no_single h.unitary yz (by rw [eq,card_singleton])
    apply eq_of_subset_of_card_le
    · exact fun b hb => mem_erase.mpr ⟨fun e => avoid (e ▸ hb),sub hb⟩
    · have := h.lr z (mem_sdiff.mp hz).1
      have := large.upper
      omega
  have count := h.avoid hx size
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < (H \ component M x).card by have := large.lower; omega)
  have low := h.lr z (mem_sdiff.mp hz).1
  have eq := all z hz
  have ce := congrArg Finset.card eq
  have := large.upper
  have many : 1 < (H \ component M x).card := by omega
  obtain ⟨w,hw,wz⟩ := exists_mem_ne many z
  exact h.distinct (mem_sdiff.mp hz).1 wz.symm (by omega) ((all w hw).trans eq.symm)

theorem mixed (large : Large H K) (hx : x ∈ H) (size : (row M x).card = 3)
    (hy : y ∈ component M x) (ne : y ≠ x) :
    (row M y).card = 4 ∧ (row M y ∩ row M x).card = 2 ∧
      (row M y \ row M x).card = 2 := by
  have yh := h.component_sub hx hy
  have lo := h.lr y yh
  have high := h.ur y yh
  have one := h.not_one_outside large hx size yh
  have total := card_inter_add_card_sdiff (row M y) (row M x)
  obtain ⟨a,ha⟩ := mem_component.mp hy
  have bound := at_least_two h.unitary ne (mem_inter.mp ha).2 (mem_inter.mp ha).1
  have pos : 0 < (row M y \ row M x).card := by
    by_contra! no
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero no))
    exact h.distinct hx ne.symm size (eq_of_subset_of_card_le sub (by omega))
  omega

/-- For either size, three different retained rows of weight three
would require nine available columns. -/
lemma triple_count (large : Large H K) : (triples M H).card ≤ 2 := by
  have data (x) (hx : x ∈ triples M H) := mem_filter.mp hx
  have dis : (↑(triples M H) : Set ι).PairwiseDisjoint (row M) := by
    intro x hx y hy xy
    apply disjoint_left.mpr
    intro a ha hb
    have e := h.mixed large (data x hx).1 (data x hx).2
      (mem_component.mpr ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩) xy.symm
    exact (by omega : (4 : ℕ) ≠ 3) (e.1.symm.trans (data y hy).2)
  have le := card_le_card (show (triples M H).biUnion (row M) ⊆ K from
    biUnion_subset.mpr fun x hx => h.rows x (data x hx).1)
  rw [card_biUnion dis,sum_congr rfl (fun x hx => (data x hx).2),
    sum_const,Nat.nsmul_eq_mul,← large.size] at le
  have := large.upper
  omega

end Window
end Nonclassical.Seven
