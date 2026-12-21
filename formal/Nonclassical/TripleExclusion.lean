module

public import Nonclassical.MixedRows

/-! # On seven letters there is no row of weight three -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
  {H K : Finset ι} {x y z a b : ι}

omit [Fintype ι] in
lemma pair_exhausts {U : Finset ι} (le : U.card ≤ 2) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) :
    U = {a,b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
  rwa [card_pair ne]

namespace Window
variable (h : Window M H K)
include h

lemma another (ne : a ≠ b) (ax : a ∈ row M x) (bx : b ∈ row M x) :
    ∃ z, z ≠ x ∧ a ∈ row M z ∧ b ∈ row M z := by
  have pos := card_pos.mpr (show (col M a ∩ col M b).Nonempty from
    ⟨x,mem_inter.mpr ⟨transpose.mp ax,transpose.mp bx⟩⟩)
  have no := h.noOne a b ne
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (show 1 < (col M a ∩ col M b).card by omega) x
  exact ⟨z,zx,transpose.mpr (mem_inter.mp hz).1,transpose.mpr (mem_inter.mp hz).2⟩

/-- All three pairs in the initial triple must recur. -/
lemma realize_pair (large : Large H K) (hx : x ∈ H) (size : (row M x).card = 3)
    (a) (ha : a ∈ row M x) :
    ∃ y ∈ component M x, y ≠ x ∧ row M y ∩ row M x = (row M x).erase a := by
  have two : ((row M x).erase a).card = 2 := by rw [card_erase_of_mem ha,size]
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp two
  have sub : ({b,c} : Finset ι) ⊆ row M x := eq ▸ erase_subset a _
  have bx := sub (mem_insert_self _ _)
  have cx := sub (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨y,yx,by',cy⟩ := h.another bc bx cx
  have comp := mem_component.mpr (show (row M x ∩ row M y).Nonempty from
    ⟨b,mem_inter.mpr ⟨bx,by'⟩⟩)
  have count := (h.mixed large hx size comp yx).2.1
  exact ⟨y,comp,yx,(pair_exhausts count.le (mem_inter.mpr ⟨by',bx⟩)
    (mem_inter.mpr ⟨cy,cx⟩) bc).trans eq.symm⟩

/-- A row disjoint from the initial triple has at least three letters
in the four-letter complement. It contains both outer letters of every mixed row. -/
lemma contains (large : Large H K) (hx : x ∈ H) (size : (row M x).card = 3)
    (hy : y ∈ component M x) (ne : y ≠ x) (hz : z ∈ H \ component M x) :
    row M y \ row M x ⊆ row M z := by
  have two := (h.mixed large hx size hy ne).2.2
  have lo := h.lr z (mem_sdiff.mp hz).1
  have sub := h.inside hz
  have suby := sdiff_subset_sdiff (h.rows y (h.component_sub hx hy)) (Subset.refl (row M x))
  have card := card_le_card (union_subset suby sub)
  rw [card_sdiff_of_subset (h.rows x hx),size,← large.size] at card
  have eq : (row M y \ row M x) ∩ row M z = row M y ∩ row M z := by
    ext a
    rw [mem_inter,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_sdiff.mp (sub h.2)).2⟩,h.2⟩⟩
  have yz : y ≠ z := fun e => (mem_sdiff.mp hz).2 (e ▸ hy)
  have no := no_single h.unitary yz
  rw [← eq] at no
  have upper := large.upper
  have sum := card_union_add_card_inter (row M y \ row M x) (row M z)
  have same := eq_of_subset_of_card_le
    (show (row M y \ row M x) ∩ row M z ⊆ row M y \ row M x from inter_subset_left)
    (show (row M y \ row M x).card ≤ ((row M y \ row M x) ∩ row M z).card by omega)
  exact fun a ha => (mem_inter.mp (same.symm ▸ ha : a ∈ (row M y \ row M x) ∩ row M z)).2

lemma outer_unique (large : Large H K) (seven : H.card = 7) (hx : x ∈ H)
    (size : (row M x).card = 3) (hy : y ∈ component M x) (ne : y ≠ x)
    (hz : z ∈ component M x) (yz : y ≠ z) (by' : b ∈ row M y \ row M x)
    (bz : b ∈ row M z) : row M y ∩ row M x ⊆ row M z := by
  have kb := h.rows y (h.component_sub hx hy) (mem_sdiff.mp by').1
  have sub : H \ component M x ⊆ col M b :=
    fun _ hw => transpose.mp (h.contains large hx size hy ne hw by')
  have lo := h.avoid hx size
  have hi := h.uc b kb
  have pair : col M b \ (H \ component M x) = {y,z} := by
    apply pair_exhausts _ _ _ yz
    · rw [card_sdiff_of_subset sub]
      omega
    · exact mem_sdiff.mpr ⟨transpose.mp (mem_sdiff.mp by').1,fun e => (mem_sdiff.mp e).2 hy⟩
    · exact mem_sdiff.mpr ⟨transpose.mp bz,fun e => (mem_sdiff.mp e).2 hz⟩
  intro a ha
  obtain ⟨ay,ax⟩ := mem_inter.mp ha
  have ab : a ≠ b := fun e => (mem_sdiff.mp by').2 (e ▸ ax)
  obtain ⟨w,wy,aw,bw⟩ := h.another ab ay (mem_sdiff.mp by').1
  have wx := mem_component.mpr (show (row M x ∩ row M w).Nonempty from
    ⟨a,mem_inter.mpr ⟨ax,aw⟩⟩)
  have mem : w ∈ col M b \ (H \ component M x) :=
    mem_sdiff.mpr ⟨transpose.mp bw,fun e => (mem_sdiff.mp e).2 wx⟩
  rw [pair,mem_insert,mem_singleton] at mem
  exact mem.resolve_left wy ▸ aw

theorem no_triple (seven : H.card = 7) (sizeK : K.card = 7) (hx : x ∈ H)
    (size : (row M x).card = 3) : False := by
  have large : Large H K := ⟨by omega,by omega,by omega⟩
  have : Nonempty ι := ⟨x⟩
  choose! f hf using h.realize_pair large hx size
  let parts (a : ι) := row M (f a) \ row M x
  have dis : (↑(row M x) : Set ι).PairwiseDisjoint parts := by
    intro a ha c hc ac
    obtain ⟨u,ux,ue⟩ := hf a ha
    obtain ⟨w,_,we⟩ := hf c hc
    have cu : c ∈ row M (f a) ∩ row M x := by rw [ue]; exact mem_erase.mpr ⟨ac.symm,hc⟩
    have cw : c ∉ row M (f c) := by
      intro bad
      have e := mem_inter.mpr (show c ∈ row M (f c) ∧ c ∈ row M x from ⟨bad,hc⟩)
      rw [we] at e
      exact notMem_erase _ _ e
    have diff : f a ≠ f c := fun eq => cw (eq ▸ (mem_inter.mp cu).1)
    apply disjoint_left.mpr
    intro b hb hd
    exact cw (h.outer_unique large seven hx size u ux w diff hb (mem_sdiff.mp hd).1 cu)
  have sub : (row M x).biUnion parts ⊆ K \ row M x := by
    apply biUnion_subset.mpr
    intro a ha
    exact sdiff_subset_sdiff (h.rows _ (h.component_sub hx (hf a ha).1)) (Subset.refl _)
  have each (a) (ha : a ∈ row M x) : (parts a).card = 2 :=
    (h.mixed large hx size (hf a ha).1 (hf a ha).2.1).2.2
  have count := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl each,sum_const,Nat.nsmul_eq_mul,
    card_sdiff_of_subset (h.rows x hx),size,sizeK] at count
  omega

end Window
end Nonclassical.Seven
