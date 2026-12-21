module

public import Nonclassical.Incidence

/-! # The column counts in eq:sizeB, without any catalogue hypotheses -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {x y : Cell n}

lemma mem_through {j : Fin d} {z : Cell n} :
    z ∈ line A (j,A j x) ↔ A j z = A j x := mem_line

lemma sum_except (f : Fin d → ℕ) (k : Fin d) (v : ℕ) (zero : f k = 0)
    (other : ∀ j, j ≠ k → f j = v) : ∑ j, f j = (d-1) * v := by
  rw [← sum_erase_add _ _ (mem_univ k),zero,add_zero]
  rw [sum_congr rfl (fun j hj => other j (mem_erase.mp hj).1)]
  simp

namespace IsOA
variable (oa : IsOA A)
include oa

lemma eq_of_two {j k : Fin d} (diff : j ≠ k) (hj : A j x = A j y) (hk : A k x = A k y) :
    x = y := (oa j k diff).injective (Prod.ext hj hk)

lemma fiber_bijective (l : Line d n) {k : Fin d} (diff : l.1 ≠ k) :
    Function.Bijective (fun w : Fiber A l => A k w.val) := by
  constructor
  · intro x y he
    exact Subtype.ext (oa.eq_of_two diff (x.property.trans y.property.symm) he)
  · intro c
    obtain ⟨z,hz⟩ := (oa l.1 k diff).surjective (l.2,c)
    exact ⟨⟨z,congrArg Prod.fst hz⟩,congrArg Prod.snd hz⟩

lemma line_card (hd : 2 ≤ d) (l : Line d n) : (line A l).card = n := by
  obtain ⟨k,diff⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin d) by rw [Fintype.card_fin]; omega) l.1
  have eq := Fintype.card_congr (Equiv.ofBijective _ (oa.fiber_bijective l diff.symm))
  exact (Fintype.card_subtype (fun z => A l.1 z = l.2)).symm.trans
    (eq.trans (Fintype.card_fin n))

lemma transverse {j k : Fin d} (diff : j ≠ k) (a b : Fin n) :
    (line A (j,a) ∩ line A (k,b)).card = 1 := by
  obtain ⟨x,hx⟩ := (oa j k diff).surjective (a,b)
  refine card_eq_one.mpr ⟨x,?_⟩
  ext z
  rw [mem_inter,mem_line,mem_line,mem_singleton]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact (oa j k diff).injective ((Prod.ext h₁ h₂).trans hx.symm)
  · rintro rfl
    exact ⟨congrArg Prod.fst hx,congrArg Prod.snd hx⟩

/-- On any point set omitting x, the d lines through x partition precisely
the points of the set outside D(x). -/
lemma split_at (S : Finset (Cell n)) (hx : x ∉ S) :
    (S ∩ far A x).card + ∑ j, (S ∩ line A (j,A j x)).card = S.card := by
  let T (j : Fin d) := S ∩ line A (j,A j x)
  have dis : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint T := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro z hj hk
    have eq := oa.eq_of_two ne (mem_through.mp (mem_inter.mp hj).2)
      (mem_through.mp (mem_inter.mp hk).2)
    exact hx (eq ▸ (mem_inter.mp hj).1)
  have union : univ.biUnion T = S \ far A x := by
    ext z
    simp [T,mem_through,mem_far,← exists_and_left]
  rw [← card_biUnion dis,union,card_inter_add_card_sdiff]

theorem far_card (hd : 2 ≤ d) (x : Cell n) :
    (far A x).card = (n-1) * (n+1-d) := by
  have split := oa.split_at (univ.erase x) (notMem_erase x _)
  have absent : x ∉ far A x :=
    fun h => mem_far.mp h ⟨0,by omega⟩ rfl
  simp only [erase_inter,univ_inter,erase_eq_of_notMem absent,
    card_erase_of_mem (mem_through.mpr rfl),oa.line_card hd,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,card_erase_of_mem (mem_univ _),
    Cell,Fintype.card_prod] at split
  rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm (n-1) d]
  omega

/-- Each line missing x has d-1 distinct transverse hits. -/
theorem far_on_line (hd : 2 ≤ d) (l : Line d n) (miss : x ∉ line A l) :
    (far A x ∩ line A l).card = n + 1 - d := by
  have split := oa.split_at (line A l) miss
  have zero : (line A l ∩ line A (l.1,A l.1 x)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,he⟩ := mem_inter.mp hz
    exact miss (mem_line.mpr ((mem_through.mp he).symm.trans (mem_line.mp hz)))
  rw [sum_except (fun j => (line A l ∩ line A (j,A j x)).card) l.1 1 zero
    (fun j ne => oa.transverse ne.symm l.2 (A j x)),
    oa.line_card hd,mul_one,inter_comm] at split
  omega

/-- Equation eq:sizeB. Natural subtraction also gives the correct empty
set in the affine-plane case d = n+1. -/
theorem sizeB (hd : 2 ≤ d) (c : Collinear A x y) :
    (B A x y).card = (n-d) * (n-d+1) := by
  obtain ⟨ne,k,hk⟩ := c
  have miss : y ∉ far A x := fun hy => mem_far.mp hy k hk.symm
  have split := oa.split_at (far A x) miss
  have zero : (far A x ∩ line A (k,A k y)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact mem_far.mp (mem_inter.mp hz).1 k
      ((mem_through.mp (mem_inter.mp hz).2).trans hk.symm)
  have other (j : Fin d) (hj : j ≠ k) :
      (far A x ∩ line A (j,A j y)).card = n+1-d :=
    oa.far_on_line hd _ (fun hx => ne (oa.eq_of_two hj (mem_through.mp hx) hk))
  rw [sum_except _ k _ zero other,oa.far_card hd] at split
  calc
    (B A x y).card = ((n-1)-(d-1)) * (n+1-d) := by
      rw [B,Nat.sub_mul,← split,Nat.add_sub_cancel]
    _ = _ := by
      rw [show (n-1)-(d-1) = n-d by omega]
      by_cases nd : d ≤ n
      · rw [show n+1-d = n-d+1 by omega]
      · simp [show n-d = 0 by omega]

/-- Number of rows and columns for any of the small-order tests. -/
theorem dimensions (hd : 2 ≤ d) (c : Collinear A x y) :
    Fintype.card (Line d n) = d*n ∧ Fintype.card ↥(B A x y) = (n-d)*(n-d+1) := by
  simp [Line,oa.sizeB hd c]

end IsOA

end Nonclassical.Incidence
