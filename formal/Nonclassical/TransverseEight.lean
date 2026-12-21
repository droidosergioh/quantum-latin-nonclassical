module

public import Nonclassical.TriangleRule

/-! # The transverse intersections at order eight -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {x y : Cell n} {l : Line d n}

def meet (A : Table d n) (l : Line d n) (x y : Cell n) :=
  (B A x y ∩ line A l).card

lemma as_inter (A : Table d n) (l : Line d n) (x y : Cell n) :
    B A x y ∩ line A l = (far A x ∩ line A l) ∩ (far A y ∩ line A l) := by
  ext
  simp only [mem_inter,mem_B]
  tauto

lemma meet_sum (A : Table d n) (l : Line d n) (x : Cell n) (U : Finset (Cell n)) :
    ∑ y ∈ U, meet A l x y = ∑ p ∈ far A x ∩ line A l, (far A p ∩ U).card := by
  calc
    _ = ∑ y ∈ U, ∑ p ∈ far A x ∩ line A l, if p ∈ far A y then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      rw [sum_boole,filter_mem_eq_inter,Nat.cast_id,meet,B,inter_right_comm]
    _ = ∑ p ∈ far A x ∩ line A l, ∑ y ∈ U, if y ∈ far A p then 1 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      exact sum_congr rfl (fun y _ => if_congr far_symm rfl rfl)
    _ = _ := by
      apply sum_congr rfl
      intro p _
      rw [sum_boole,filter_mem_eq_inter,Nat.cast_id,inter_comm]

lemma meet_zero (hy : y ∈ line A l) : meet A l x y = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact through_not_far hy (mem_inter.mp hz).2 (mem_B.mp (mem_inter.mp hz).1).2

lemma meet_le (A : Table d n) (l : Line d n) (x y : Cell n) :
    meet A l x y ≤ (far A x ∩ line A l).card := by
  rw [meet,as_inter]
  exact card_le_card inter_subset_left

lemma meet_union (A : Table d n) (l : Line d n) (x y : Cell n) :
    ((far A x ∩ line A l) ∪ (far A y ∩ line A l)).card + meet A l x y =
      (far A x ∩ line A l).card + (far A y ∩ line A l).card := by
  rw [meet,as_inter,card_union_add_card_inter]

lemma Flat.no_one {q : ℕ} (h : Flat A s q) (col : Collinear A x y) (l : Line d n) :
    meet A l x y ≠ 1 := by
  intro one
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have mem : z ∈ B A x y ∩ line A l := hz.symm ▸ mem_singleton_self _
  have e : ∑ w ∈ B A x y ∩ line A l, crossTerm s x y w = 0 := by
    rw [← h.comp.orthogonal col,← h.comp.sum_cross_line x y l]
    exact sum_subset inter_subset_right (fun w hw hn =>
      not_ne_iff.mp (fun hit => hn (mem_inter.mpr ⟨h.comp.cross_mem col hit,hw⟩)))
  rw [hz,sum_singleton] at e
  exact h.both (mem_inter.mp mem).1 e

namespace Four
variable {A : Table 5 8} {s : Square 8} {x y a : Cell 8} {l : Line 5 8}
variable (h : Tight A s 2)
include h

lemma size (hx : x ∉ line A l) : (far A x ∩ line A l).card = 4 :=
  h.oa.far_on_line h.two _ hx

/-- Two external supports that miss a common point must overlap. -/
lemma positive (hx : x ∉ line A l) (hy : y ∉ line A l)
    (ha : a ∈ line A l) (xno : a ∉ far A x) (yno : a ∉ far A y) :
    0 < meet A l x y := by
  have sub : (far A x ∩ line A l) ∪ (far A y ∩ line A l) ⊆ (line A l).erase a := by
    intro z hz
    rcases mem_union.mp hz with he|he
    · exact mem_erase.mpr ⟨fun e => xno (e ▸ (mem_inter.mp he).1),(mem_inter.mp he).2⟩
    · exact mem_erase.mpr ⟨fun e => yno (e ▸ (mem_inter.mp he).1),(mem_inter.mp he).2⟩
  have e := card_le_card sub
  rw [card_erase_of_mem ha,h.oa.line_card h.two] at e
  have union := meet_union A l x y
  rw [size h hx,size h hy] at union
  omega

/-- On a transverse line the six other external supports meet the
specified support twice each. No parity assumption is needed. -/
theorem transverse (hx : x ∉ line A l) (hy : y ∉ line A l) (ne : x ≠ y)
    {j : Fin 5} (diff : j ≠ l.1) (same : A j x = A j y) :
    meet A l x y = 2 := by
  let T := line A (j,A j x)
  have tx : x ∈ T := mem_through.mpr rfl
  have ty : y ∈ T := mem_through.mpr same.symm
  obtain ⟨a,ha⟩ := card_eq_one.mp (h.oa.transverse diff (A j x) l.2)
  change T ∩ line A l = {a} at ha
  have a_mem : a ∈ T ∩ line A l := ha.symm ▸ mem_singleton_self _
  obtain ⟨ta,al⟩ := mem_inter.mp a_mem
  have out {z} (tz : z ∈ T) (za : z ≠ a) : z ∉ line A l := by
    intro zl
    exact za (mem_singleton.mp (ha ▸ mem_inter.mpr ⟨tz,zl⟩))
  have xa : x ≠ a := fun e => hx (e.symm ▸ al)
  have ya : y ≠ a := fun e => hy (e.symm ▸ al)
  have lower (z) (hz : z ∈ (T.erase a).erase x) : 2 ≤ meet A l x z := by
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨za,tz⟩ := mem_erase.mp hz
    have pos := positive h hx (out tz za) al (through_not_far tx ta) (through_not_far tz ta)
    have notOne := h.toFlat.no_one (collinear tx tz zx.symm) l
    omega
  have total : ∑ z ∈ T, meet A l x z = 16 := by
    rw [meet_sum]
    have each (z) (hz : z ∈ far A x ∩ line A l) : (far A z ∩ T).card = 4 :=
      size h (l := (j,A j x)) (fun tz => through_not_far tx tz (mem_inter.mp hz).1)
    rw [sum_congr rfl each,sum_const,size h hx,Nat.nsmul_eq_mul]
  have rest : ∑ z ∈ (T.erase a).erase x, meet A l x z =
      ∑ _z ∈ (T.erase a).erase x, 2 := by
    have xx : meet A l x x = 4 := by rw [meet,B,inter_self,size h hx]
    have tx' := mem_erase.mpr ⟨xa,tx⟩
    have card : T.card = 8 := h.oa.line_card h.two _
    rw [← sum_erase_add _ _ ta,meet_zero al,← sum_erase_add _ _ tx',xx] at total
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tx',card_erase_of_mem ta,card]
    omega
  exact ((sum_eq_sum_iff_of_le lower).mp rest.symm y
    (mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨ya,ty⟩⟩)).symm

theorem different_parallels (hx : x ∉ line A l) (hy : y ∉ line A l)
    (ne : A l.1 x ≠ A l.1 y) : meet A l x y = 2 := by
  rcases far_or_collinear (show x ≠ y from fun e => ne (by rw [e])) with adj|⟨xy,j,hj⟩
  · exact h.terms_exact adj hx hy
  · exact transverse h hx hy xy (fun e => ne (e ▸ hj)) hj

end Four
end Nonclassical.Incidence
