module

public import Nonclassical.Regular
public import Nonclassical.Multiplicity

/-!
# No order-nine square has weight three on every transition

Compare a third row to two bases with the three-block pattern.
Expansion on either basis must stay inside a single block. The column
orthogonality then forces too many disjoint supports.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n : ℕ} {s : Square n}

/-- A nonzero inner product needs a common coefficient on every row. -/
lemma IsSquare.meet_of_inner (hs : IsSquare s) {x y : Cell n}
    (hne : inner ℂ (s x) (s y) ≠ 0) (r : Fin n) :
    (support s x r ∩ support s y r).Nonempty := by
  obtain ⟨B,hB⟩ := hs.row r
  have e := B.sum_inner_mul_inner (s x) (s y)
  rw [hB] at e
  by_contra miss
  apply hne
  rw [← e]
  apply sum_eq_zero
  intro a _
  by_contra nonzero
  exact miss ⟨a,mem_inter.mpr ⟨mem_support.mpr (left_ne_zero_of_mul nonzero),
    mem_support.mpr ((not_congr inner_eq_zero_symm).mp (right_ne_zero_of_mul nonzero))⟩⟩

namespace Nine

/-- Weight three in every comparison with a different grid row. -/
def AllThree (s : Square 9) : Prop :=
  ∀ (x : Cell 9) (r : Fin 9), r ≠ x.1 → (support s x r).card = 3

variable {s : Square 9} (hs : IsSquare s) (all : AllThree s)
include hs all

lemma regular {r q : Fin 9} (ne : r ≠ q) : Transition.Regular (transition s r q) where
  unitary := hs.transition_unitary r q
  rows a := by rw [transition_row]; exact all (r,a) q ne.symm
  cols b := by rw [transition_col]; exact all (q,b) r ne

lemma same_block {r q a b c : Fin 9} (ne : r ≠ q)
    (ha : c ∈ support s (q,a) r) (hb : c ∈ support s (q,b) r) :
    support s (q,a) r = support s (q,b) r := by
  rw [← transition_row] at ha hb
  rw [← transition_row,← transition_row]
  exact (regular hs all ne.symm).same (Fintype.card_fin 9) ha hb

/-- Suppose the expansion of x on row q uses entries a and b from
different blocks. Then its support on row r meets the block of a
in at least two positions. A single position would force all three
entries of the block on row q, leaving no room for b. -/
private lemma two_in_block {r q a b : Fin 9} {x : Cell 9}
    (ne : r ≠ q) (hq : q ≠ x.1) (ha : a ∈ support s x q) (hb : b ∈ support s x q)
    (diff : support s (q,a) r ≠ support s (q,b) r) :
    2 ≤ (support s x r ∩ support s (q,a) r).card := by
  obtain ⟨c,hc⟩ := hs.meet_of_inner (mem_support.mp ha) r
  have pos := card_pos.mpr (show (support s x r ∩ support s (q,a) r).Nonempty from ⟨c,hc⟩)
  by_contra! less
  have one : (support s x r ∩ support s (q,a) r).card = 1 := by omega
  have sub : support s (r,c) q ⊆ support s x q := by
    intro k hk
    have ck : c ∈ support s (q,k) r :=
      mem_support.mpr ((not_congr inner_eq_zero_symm).mp (mem_support.mp hk))
    have same := same_block hs all ne (mem_inter.mp hc).2 ck
    apply mem_support.mpr
    intro orth
    exact hs.inter_ne_one orth r (by rw [← same,one])
  have eq := eq_of_subset_of_card_le sub (by rw [all x q hq,all (r,c) q ne.symm])
  have cb : c ∈ support s (q,b) r :=
    mem_support.mpr ((not_congr inner_eq_zero_symm).mp (mem_support.mp (eq.symm ▸ hb)))
  exact diff (same_block hs all ne (mem_inter.mp hc).2 cb)

/-- All entries hit on q use the same triple on r. -/
theorem one_block {r q a b : Fin 9} {x : Cell 9}
    (ne : r ≠ q) (hr : r ≠ x.1) (hq : q ≠ x.1)
    (ha : a ∈ support s x q) (hb : b ∈ support s x q) :
    support s (q,a) r = support s (q,b) r := by
  by_contra diff
  have a2 := two_in_block hs all ne hq ha hb diff
  have b2 := two_in_block hs all ne hq hb ha (Ne.symm diff)
  have dis : Disjoint (support s x r ∩ support s (q,a) r)
      (support s x r ∩ support s (q,b) r) := by
    apply disjoint_left.mpr
    intro c hca hcb
    exact diff (same_block hs all ne (mem_inter.mp hca).2 (mem_inter.mp hcb).2)
  have le := card_le_card (union_subset
    (inter_subset_left : support s x r ∩ support s (q,a) r ⊆ support s x r)
    (inter_subset_left : support s x r ∩ support s (q,b) r ⊆ support s x r))
  rw [card_union_of_disjoint dis, all x r hr] at le
  omega

/-- The nonzero positions for x on distinct other grid rows would
have to occur in disjoint grid columns. -/
lemma disjoint_rows (x : Cell 9) {r q : Fin 9} (hr : r ≠ x.1) (hq : q ≠ x.1)
    (ne : r ≠ q) : Disjoint (support s x r) (support s x q) := by
  apply disjoint_left.mpr
  intro c hcr hcq
  obtain ⟨b,hb⟩ := hs.meet_of_inner (mem_support.mp hcr) q
  have hcb : c ∈ support s (q,b) r :=
    mem_support.mpr ((not_congr inner_eq_zero_symm).mp (mem_support.mp (mem_inter.mp hb).2))
  rw [one_block hs all ne hr hq (mem_inter.mp hb).1 hcq] at hcb
  exact mem_support.mp hcb (hs.along_col (fun e => ne (congrArg Prod.fst e.symm)) rfl)

theorem no_all_three : False := by
  let x : Cell 9 := (0,0)
  let R := univ.erase x.1
  have dis : (↑R : Set (Fin 9)).PairwiseDisjoint (support s x) := by
    intro r hr q hq ne
    exact disjoint_rows hs all x (mem_erase.mp hr).1 (mem_erase.mp hq).1 ne
  have e := card_le_univ (R.biUnion (support s x))
  rw [card_biUnion dis,sum_congr rfl (fun r hr => all x r (mem_erase.mp hr).1),
    sum_const, Nat.nsmul_eq_mul, Fintype.card_fin] at e
  change R.card * 3 ≤ 9 at e
  unfold R at e
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at e
  omega

end Nine

end Nonclassical
