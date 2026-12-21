module

public import Nonclassical.TransverseEight

/-! # The parallel-line blocks by a second incidence count -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Four
open Finset
variable {A : Table 5 8} {s : Square 8} {x y a p : Cell 8} {l : Line 5 8}
variable (h : Tight A s 2)
include h

/-- Count overlaps with all supports containing a chosen letter.
That letter occurs 28 times, and any two distinct letters occur together 12 times. -/
lemma total (hx : x ∉ line A l) (ha : a ∈ far A x ∩ line A l) :
    ∑ y ∈ far A a, meet A l x y = 64 := by
  rw [meet_sum,← sum_erase_add _ _ ha,inter_self,h.far_size]
  have each (z) (hz : z ∈ (far A x ∩ line A l).erase a) : (far A z ∩ far A a).card = 12 :=
    h.orthogonal_size (collinear (mem_inter.mp (mem_erase.mp hz).2).2
      (mem_inter.mp ha).2 (mem_erase.mp hz).1)
  rw [sum_congr rfl each,sum_const,card_erase_of_mem ha,size h hx,Nat.nsmul_eq_mul]
  decide

/-- On the parallel through x, the four cells using a common letter of L
must have the very same support as x. -/
theorem parallel (hx : x ∉ line A l) (same : A l.1 x = A l.1 y)
    (ha : a ∈ far A x ∩ line A l) (ya : a ∈ far A y) :
    far A x ∩ line A l = far A y ∩ line A l := by
  let P := line A (l.1,A l.1 x)
  let U := far A a ∩ P
  have al := (mem_inter.mp ha).2
  have ya' := far_symm.mp ya
  have yu : y ∈ U := mem_inter.mpr ⟨ya',mem_through.mpr same.symm⟩
  have pa : a ∉ P := fun e => hx (mem_line.mpr ((mem_through.mp e).symm.trans (mem_line.mp al)))
  have sizeU : U.card = 4 := size h (l := (l.1,A l.1 x)) pa
  have sub : U ⊆ far A a := inter_subset_left
  have out {w} (wa : w ∈ far A a) : w ∉ line A l := fun e => through_not_far al e wa
  have other (z) (hz : z ∈ far A a \ U) : meet A l x z = 2 := by
    obtain ⟨za,no⟩ := mem_sdiff.mp hz
    exact different_parallels h hx (out za) (fun e => no
      (mem_inter.mpr ⟨za,mem_through.mpr e.symm⟩))
  have sum := sum_sdiff (f := meet A l x) sub
  rw [total h hx ha,sum_congr rfl other,sum_const,Nat.nsmul_eq_mul,
    card_sdiff_of_subset sub,h.far_size,sizeU] at sum
  have bound (z) (_ : z ∈ U) : meet A l x z ≤ 4 := (meet_le A l x z).trans_eq (size h hx)
  have e : ∑ z ∈ U, meet A l x z = ∑ _z ∈ U, 4 := by
    rw [sum_const,Nat.nsmul_eq_mul,sizeU]
    norm_num at sum
    omega
  have xy := (sum_eq_sum_iff_of_le bound).mp e y yu
  rw [meet,as_inter] at xy
  have left := eq_of_subset_of_card_le inter_subset_left ((size h hx).trans xy.symm).le
  have right := eq_of_subset_of_card_le inter_subset_right ((size h (out ya')).trans xy.symm).le
  exact left.symm.trans right

/-- The zero corners of a rectangle force the fourth zero. -/
theorem rectangle {j : Fin 5} (same : A j x = A j y)
    (other : A j a = A j p) (diff : A j x ≠ A j a)
    (xa : a ∉ far A x) (ya : a ∉ far A y) (xp : p ∉ far A x) :
    p ∉ far A y := by
  let L : Line 5 8 := (j,A j a)
  have al : a ∈ line A L := mem_through.mpr rfl
  have pl : p ∈ line A L := mem_through.mpr other.symm
  have hx : x ∉ line A L := fun e => diff (mem_through.mp e)
  have hy : y ∉ line A L := fun e => diff (same.trans (mem_through.mp e))
  obtain ⟨w,hw⟩ := card_pos.mp (positive h hx hy al xa ya)
  obtain ⟨hwb,hwl⟩ := mem_inter.mp hw
  obtain ⟨wx,wy⟩ := mem_B.mp hwb
  have eq := parallel h hx same (mem_inter.mpr ⟨wx,hwl⟩) wy
  intro yp
  exact xp (mem_inter.mp (eq.symm ▸ (show p ∈ far A y ∩ line A L from
    mem_inter.mpr ⟨yp,pl⟩))).1

end Nonclassical.Incidence.Four
