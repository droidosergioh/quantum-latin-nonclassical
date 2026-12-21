module

public import Nonclassical.SevenRectangles

/-! # The chain of opposite corners on a 2-(7,4,2) design -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset

lemma outside_letter {R X Y W : Finset (Fin 7)} (size : R.card = 4) (sw : W.card = 4)
    (xy : (X ∩ Y).card = 2) (rw : (W ∩ R).card = 2)
    (no : Disjoint (R ∩ X) (R ∩ Y)) :
    ∃ e, e ∈ X ∧ e ∈ Y ∧ e ∈ W ∧ e ∉ R := by
  have sub : X ∩ Y ⊆ univ \ R := by
    intro z hz
    obtain ⟨zx,zy⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun zr =>
      disjoint_left.mp no (mem_inter.mpr ⟨zr,zx⟩) (mem_inter.mpr ⟨zr,zy⟩)⟩
  have ans := card_le_card (union_subset sub (sdiff_subset_sdiff (subset_univ W) (Subset.refl R)))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size] at ans
  have n := card_inter_add_card_sdiff W R
  have m := card_union_add_card_inter (X ∩ Y) (W \ R)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (X ∩ Y ∩ (W \ R)).card by omega)
  obtain ⟨e₁,e₂⟩ := mem_inter.mp he
  exact ⟨e,(mem_inter.mp e₁).1,(mem_inter.mp e₁).2,mem_sdiff.mp e₂⟩

/-- Opposite-corner equalities propagate through every row. -/
theorem design_equal (R : Fin 7 → Finset (Fin 7)) (L : Fin 7 → Fin 7 → ℝ)
    (size : ∀ j, (R j).card = 4)
    (two : ∀ {i j}, i ≠ j → (R i ∩ R j).card = 2)
    (pair_row : ∀ {i a b}, a ≠ b → a ∈ R i → b ∈ R i →
      ∃ j, i ≠ j ∧ R i ∩ R j = {a,b})
    (opposite : ∀ {i j a b}, i ≠ j → a ≠ b → a ∈ R i → b ∈ R i → a ∈ R j → b ∈ R j →
      L i a = L j b)
    {i a b : Fin 7} (ia : a ∈ R i) (ib : b ∈ R i) : L i a = L i b := by
  by_cases ab : a = b
  · rw [ab]
  have rest : (R i \ {a,b}).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset ia (singleton_subset_iff.mpr ib)),size,card_pair ab]
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp rest
  have data (k) (hk : k ∈ ({c,d} : Finset _)) : k ∈ R i ∧ k ≠ a ∧ k ≠ b := by
    rw [← eq,mem_sdiff,mem_insert,mem_singleton,not_or] at hk
    exact hk
  obtain ⟨ic,ca,cb⟩ := data c (by simp)
  obtain ⟨id',da,db⟩ := data d (by simp)
  obtain ⟨j,ij,je⟩ := pair_row ca.symm ia ic
  obtain ⟨k,ik,ke⟩ := pair_row db.symm ib id'
  obtain ⟨w,iw,we⟩ := pair_row cd ic id'
  change R i ∩ R j = {a,c} at je
  change R i ∩ R k = {b,d} at ke
  change R i ∩ R w = {c,d} at we
  have subJ : ({a,c} : Finset _) ⊆ R j := je ▸ inter_subset_right
  have subK : ({b,d} : Finset _) ⊆ R k := ke ▸ inter_subset_right
  have subW : ({c,d} : Finset _) ⊆ R w := we ▸ inter_subset_right
  have ja := subJ (mem_insert_self _ _)
  have jc := subJ (mem_insert_of_mem (mem_singleton_self _))
  have kb := subK (mem_insert_self _ _)
  have kd := subK (mem_insert_of_mem (mem_singleton_self _))
  have wc := subW (mem_insert_self _ _)
  have wd := subW (mem_insert_of_mem (mem_singleton_self _))
  have no : Disjoint (R i ∩ R j) (R i ∩ R k) := by
    rw [je,ke]
    simp [Ne.symm ab,da,Ne.symm cb,Ne.symm cd]
  have jk : j ≠ k := fun e => disjoint_left.mp no (mem_inter.mpr ⟨ia,ja⟩)
    (mem_inter.mpr ⟨ia,e ▸ ja⟩)
  have jw : j ≠ w := fun e => disjoint_left.mp no (mem_inter.mpr ⟨id',e.symm ▸ wd⟩)
    (mem_inter.mpr ⟨id',kd⟩)
  have wk : w ≠ k := fun e => disjoint_left.mp no (mem_inter.mpr ⟨ic,jc⟩)
    (mem_inter.mpr ⟨ic,e ▸ wc⟩)
  obtain ⟨e,ej,ek,ew,out⟩ := outside_letter (size i) (size w) (two jk)
    (two iw.symm) no
  have ce : c ≠ e := fun eq => out (eq ▸ ic)
  have ed : e ≠ d := fun eq => out (eq.symm ▸ id')
  calc
    _ = L j c := opposite ij ca.symm ia ic ja jc
    _ = L w e := opposite jw ce jc ej wc ew
    _ = L k d := opposite wk ed ew wd ek kd
    _ = _ := opposite ik.symm db kd kb id' ib

end Nonclassical.Seven
