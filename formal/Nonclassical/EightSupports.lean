module

public import Nonclassical.EightPhases
public import Nonclassical.ParallelEight

/-! # Parity, complementarity and the fourteen supports at order eight -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Four
open Finset
open scoped Classical

lemma balanced {ι : Type} {S : Finset ι} {f : ι → ℂ} {a : ℂ}
    (ne : a ≠ 0) (two : ∀ i ∈ S, f i = a ∨ f i = -a) (zero : ∑ i ∈ S, f i = 0) :
    Even S.card := by
  let P (i) := f i = a
  have split := sum_filter_add_sum_filter_not S P f
  have pos (i) (hi : i ∈ S.filter P) : f i = a := (mem_filter.mp hi).2
  have neg (i) (hi : i ∈ S.filter (fun i => ¬P i)) : f i = -a :=
    (two i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
  rw [zero,sum_congr rfl pos,sum_congr rfl neg,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_neg,← sub_eq_add_neg,← sub_mul] at split
  have eq : (S.filter P).card = (S.filter (fun i => ¬P i)).card := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_right ne)
  have size := card_filter_add_card_filter_not (s := S) P
  rw [← eq] at size
  exact ⟨_,size.symm⟩

variable {A : Table 5 8} {s : Square 8} {x y a : Cell 8} {l : Line 5 8}
variable (h : Tight A s 2)
include h

theorem even (hx : x ∉ line A l) (hy : y ∉ line A l) :
    Even (meet A l x y) := by
  by_cases ne : x = y
  · subst y
    rw [meet,B,inter_self,size h hx]
    exact ⟨2,rfl⟩
  rcases far_or_collinear ne with adj|col
  · rw [meet,h.terms_exact adj hx hy]
    exact ⟨1,rfl⟩
  obtain ⟨a,nz,e,_,_⟩ := phases h col
  apply balanced (f := crossTerm s x y) nz
  · intro z hz
    have mem := mem_image_of_mem (crossTerm s x y) (mem_inter.mp hz).1
    rwa [e,mem_insert,mem_singleton] at mem
  · rw [h.toFlat.on_line hx hy,h.comp.orthogonal col]

lemma same_parallel (hx : x ∉ line A l) (hy : y ∉ line A l)
    (same : far A x ∩ line A l = far A y ∩ line A l) : A l.1 x = A l.1 y := by
  by_contra ne
  have e := different_parallels h hx hy ne
  rw [meet,as_inter,← same,inter_self,size h hx] at e
  contradiction

theorem complementary (hx : x ∉ line A l) (hy : y ∉ line A l)
    (par : A l.1 x = A l.1 y) (ne : far A x ∩ line A l ≠ far A y ∩ line A l) :
    far A y ∩ line A l = line A l \ (far A x ∩ line A l) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun e =>
      ne (parallel h hx par e (mem_inter.mp hz).1)⟩
  rw [card_sdiff_of_subset inter_subset_right,size h hx,size h hy,h.oa.line_card h.two]

/-- Equality of supports identifies a class on a single parallel. -/
lemma entire_class (hx : x ∉ line A l) (ha : a ∈ far A x ∩ line A l) :
    ((univ \ line A l).filter (fun y => components A s y l = components A s x l)) =
      far A a ∩ line A (l.1,A l.1 x) := by
  ext y
  simp only [mem_filter,mem_sdiff,mem_univ,true_and,mem_inter,mem_through]
  constructor
  · rintro ⟨hy,e⟩
    rw [h.toFlat.components_eq hy,h.toFlat.components_eq hx] at e
    have ay : a ∈ far A y ∩ line A l := e.symm ▸ ha
    exact ⟨far_symm.mp (mem_inter.mp ay).1,same_parallel h hy hx e⟩
  · rintro ⟨ya,par⟩
    have hy : y ∉ line A l := fun yl => through_not_far (mem_inter.mp ha).2 yl ya
    rw [h.toFlat.components_eq hy,h.toFlat.components_eq hx]
    exact ⟨hy,(parallel h hx par.symm ha (far_symm.mp ya)).symm⟩

theorem four_each (hx : x ∉ line A l) :
    ((univ \ line A l).filter (fun y => components A s y l = components A s x l)).card = 4 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (far A x ∩ line A l).card by rw [size h hx]; decide)
  rw [entire_class h hx ha]
  exact size h (fun al => through_not_far (mem_through.mpr rfl) al (mem_inter.mp ha).1)

theorem fourteen (l : Line 5 8) :
    ((univ \ line A l).image (fun x => components A s x l)).card = 14 := by
  let S := univ \ line A l
  let f (x) := components A s x l
  have sizeS : S.card = 56 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,h.oa.line_card h.two]
    simp [Cell]
  have each (c) (hc : c ∈ S.image f) : (S.filter (fun x => f x = c)).card = 4 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact four_each h (mem_sdiff.mp hx).2
  have e := card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑S : Set _) (↑(S.image f) : Set _) from fun _ hx => mem_image_of_mem _ hx)
  rw [sizeS,sum_congr rfl each,sum_const,Nat.nsmul_eq_mul] at e
  change (S.image f).card = 14
  omega

end Nonclassical.Incidence.Four
