module

public import Nonclassical.ParallelEight

/-! # Excluding q = 2 without a catalogue or binary elimination -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence

namespace Incidence.Four
variable {A : Table 5 8} {s : Square 8} {x y : Cell 8} {l : Line 5 8}

/-- A pair of supports with intersection two misses only two letters in common. -/
lemma missing_two (h : Tight A s 2) (hx : x ∉ line A l) (hy : y ∉ line A l)
    (both : meet A l x y = 2) :
    (line A l \ ((far A x ∩ line A l) ∪ (far A y ∩ line A l))).card = 2 := by
  have count := meet_union A l x y
  rw [both,size h hx,size h hy] at count
  rw [card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),
    h.oa.line_card h.two]
  omega

/-- Two points in a transversal omit the crossing and the respective column
mates. The rectangle property would make all three omissions common. -/
theorem impossible (h : Tight A s 2) : False := by
  let o : Cell 8 := (0,0)
  let L : Line 5 8 := (0,A 0 o)
  let T : Line 5 8 := (1,A 1 o)
  have ol : o ∈ line A L := mem_through.mpr rfl
  have ot : o ∈ line A T := mem_through.mpr rfl
  have cross {u} (ul : u ∈ line A L) (ut : u ∈ line A T) : u = o :=
    h.oa.eq_of_two (show (0 : Fin 5) ≠ 1 by decide) (mem_through.mp ul) (mem_through.mp ut)
  obtain ⟨x,xt,xo⟩ := exists_mem_ne (show 1 < (line A T).card by rw [h.oa.line_card h.two]; decide) o
  have xl : x ∉ line A L := fun e => xo (cross e xt)
  obtain ⟨p,hp⟩ := (h.oa 0 2 (by decide)).surjective (A 0 o,A 2 x)
  obtain ⟨pl',px⟩ := Prod.mk.inj hp
  have pl : p ∈ line A L := mem_through.mpr pl'
  have po : p ≠ o := by
    intro e
    apply xo
    exact h.oa.eq_of_two (show (1 : Fin 5) ≠ 2 by decide) (mem_through.mp xt)
      (px.symm.trans (congrArg (A 2) e))
  have small : (insert o (insert p (far A x ∩ line A L))).card < (line A L).card := by
    have e := card_insert_le o (insert p (far A x ∩ line A L))
    have f := card_insert_le p (far A x ∩ line A L)
    rw [size h xl] at f
    rw [h.oa.line_card h.two]
    omega
  obtain ⟨w,wl,out⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_inter,wl,and_true,not_or] at out
  obtain ⟨wo,wp,wx⟩ := out
  obtain ⟨y,hy⟩ := (h.oa 1 2 (by decide)).surjective (A 1 o,A 2 w)
  obtain ⟨yt',yw⟩ := Prod.mk.inj hy
  have yt : y ∈ line A T := mem_through.mpr yt'
  have yl : y ∉ line A L := by
    intro e
    exact wo (h.oa.eq_of_two (show (0 : Fin 5) ≠ 2 by decide) (mem_through.mp wl)
      (yw.symm.trans (congrArg (A 2) (cross e yt))))
  have diff : A 2 x ≠ A 2 w := by
    intro e
    exact wp (h.oa.eq_of_two (show (0 : Fin 5) ≠ 2 by decide)
      ((mem_through.mp wl).trans pl'.symm) (px.trans e).symm)
  have xy : x ≠ y := fun e => diff ((congrArg (A 2) e).trans yw)
  have both := transverse h xl yl xy (show (1 : Fin 5) ≠ 0 by decide)
    ((mem_through.mp xt).trans yt'.symm)
  have py : p ∉ far A y := by
    intro adj
    exact rectangle h px.symm yw.symm diff wx (through_not_far pl wl)
      (through_not_far xt yt) (far_symm.mp adj)
  have missed : ({o,p,w} : Finset (Cell 8)) ⊆
      line A L \ ((far A x ∩ line A L) ∪ (far A y ∩ line A L)) := by
    intro z hz
    rw [mem_sdiff,mem_union,mem_inter,mem_inter]
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨ol,not_or.mpr ⟨fun e => through_not_far xt ot e.1,fun e => through_not_far yt ot e.1⟩⟩
    · exact ⟨pl,not_or.mpr ⟨fun e => mem_far.mp e.1 2 px,fun e => py e.1⟩⟩
    · exact ⟨wl,not_or.mpr ⟨fun e => wx e.1,fun e => mem_far.mp e.1 2 yw.symm⟩⟩
  have e := card_le_card missed
  rw [card_insert_of_notMem (by simp [Ne.symm po,Ne.symm wo]),card_pair (Ne.symm wp),
    missing_two h xl yl both] at e
  omega

end Incidence.Four

theorem no_equality_two {n t : ℕ} {A : Table (t+1) n} {s : Square n} (h : Tight A s 2) :
    False := by
  have size := h.size
  have param := h.parameter
  obtain rfl : t = 4 := by omega
  obtain rfl : n = 8 := by omega
  exact Four.impossible h

theorem strict_eight {v : Family 4 8} (h : IsFamily v) : HasClassicalLabels v := by
  apply h.classical_labels_iff.mpr
  intro i
  apply (classical_iff (h.square i)).mpr
  intro nc
  obtain ⟨q,A,e⟩ := tight_of_equality h nc (by decide)
  have size := e.size
  have large := e.large
  have eq : q = 2 := by nlinarith
  subst q
  exact no_equality_two e

end Nonclassical
