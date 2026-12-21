module

public import Nonclassical.SevenBlock

/-! # Two equal support triples force an isolated three-by-three block -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
  {H K : Finset ι} {x y z a b : ι}

/-- The retained rows and columns after deleting the common full rays.
The full matrix is still unitary, so no change of index types is needed. -/
structure Window (M : Matrix ι ι ℂ) (H K : Finset ι) : Prop where
  unitary : M ∈ Matrix.unitaryGroup ι ℂ
  rows : ∀ i ∈ H, row M i ⊆ K
  cols : ∀ a ∈ K, col M a ⊆ H
  lr : ∀ i ∈ H, 3 ≤ (row M i).card
  ur : ∀ i ∈ H, (row M i).card ≤ 4
  lc : ∀ a ∈ K, 3 ≤ (col M a).card
  uc : ∀ a ∈ K, (col M a).card ≤ 4
  noOne : ∀ a b, a ≠ b → (col M a ∩ col M b).card ≠ 1
  block : ∀ (I J : Finset ι), I.card = 3 → J.card = 3 →
    (∀ i ∈ I, row M i = J) → (∀ j ∈ J, col M j = I) → False

lemma at_least_two (uni : M ∈ Matrix.unitaryGroup ι ℂ) (ne : x ≠ y)
    (ha : a ∈ row M x) (hb : a ∈ row M y) : 2 ≤ (row M x ∩ row M y).card := by
  have pos := card_pos.mpr (show (row M x ∩ row M y).Nonempty from ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩)
  have := no_single uni ne
  omega

omit [Fintype ι] in
lemma third {S : Finset ι} (large : 3 ≤ S.card) (x y : ι) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  have le : ({x,y} : Finset ι).card < S.card := by
    have e := card_insert_le x ({y} : Finset _)
    rw [card_singleton] at e
    omega
  obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card le
  exact ⟨z,hz,by simpa using no⟩

/-- Eliminate a common column in a linear combination of two rows.
If the resulting vector has only one possible nonzero coordinate,
that column is supported on the two original rows. -/
lemma elimination (u : M ∈ Matrix.unitaryGroup ι ℂ) (xy : x ≠ y)
    (same : row M y = row M x) (size : (row M x).card = 3)
    (mincol : ∀ c ∈ row M x, 3 ≤ (col M c).card)
    (inter : (row M x ∩ row M z).card = 2) : False := by
  have xz : x ≠ z := by rintro rfl; rw [inter_self,size] at inter; contradiction
  have yz : y ≠ z := by rintro rfl; rw [same,inter_self,size] at inter; contradiction
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp inter
  have first : a ∈ row M x ∩ row M z := by rw [eq]; simp
  have second : b ∈ row M x ∩ row M z := by rw [eq]; simp
  have ax := (mem_inter.mp first).1
  have byz := (mem_inter.mp second).2
  have e := dot_inter u xz
  have f := dot_inter u yz
  rw [eq,sum_pair ab] at e
  rw [same,eq,sum_pair ab] at f
  let D (j : ι) := M y a * M x j - M x a * M y j
  have kill : D b = 0 := by
    apply (mul_eq_zero.mp (show D b * star (M z b) = 0 from ?_)).resolve_right
      (star_ne_zero.mpr (mem_row.mp byz))
    unfold D
    linear_combination M y a * e - M x a * f
  have dotD (i) : ∑ j, D j * star (M i j) =
      M y a * (if x = i then 1 else 0) - M x a * (if y = i then 1 else 0) := by
    rw [← dot u x i,← dot u y i,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold D
    ring
  obtain ⟨c,hc,ca,cb⟩ := third (show 3 ≤ (row M x).card from size.ge) a b
  have union : row M x = insert c {a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hc (insert_subset ax (singleton_subset_iff.mpr (mem_inter.mp second).1))
    · rw [size,card_insert_of_notMem (by simp [ca,cb]),card_pair ab]
  have only (i) : ∑ j, D j * star (M i j) = D c * star (M i c) := by
    apply sum_eq_single_of_mem c (mem_univ c)
    intro j _ jc
    by_cases hj : j ∈ row M x
    · rw [union,mem_insert,mem_insert,mem_singleton] at hj
      rcases hj with e | rfl | rfl
      · contradiction
      · simp [D,mul_comm]
      · rw [kill,zero_mul]
    have zx := not_ne_iff.mp (mt mem_row.mpr hj)
    have zy := not_ne_iff.mp (mt mem_row.mpr (show j ∉ row M y by rwa [same]))
    simp [D,zx,zy]
  obtain ⟨w,hw,wx,wy⟩ := third (mincol c hc) x y
  have g := dotD w
  rw [only,ite_eq_right wx.symm,ite_eq_right wy.symm,mul_zero,mul_zero,sub_zero] at g
  have zero := (mul_eq_zero.mp g).resolve_right (star_ne_zero.mpr (mem_col.mp hw))
  have p := dotD x
  rw [only,zero,zero_mul,ite_eq_left rfl,ite_eq_right xy.symm,mul_zero,sub_zero,mul_one] at p
  exact mem_row.mp (show a ∈ row M y by rwa [same]) p.symm

namespace Window
variable (h : Window M H K)
include h

lemma repeated_sub (hx : x ∈ H) (xy : x ≠ y) (same : row M y = row M x)
    (size : (row M x).card = 3) (hit : (row M x ∩ row M z).Nonempty) :
    row M x ⊆ row M z := by
  have low := card_pos.mpr hit
  have notOne : (row M x ∩ row M z).card ≠ 1 := by
    by_cases xz : x = z
    · subst z; rw [inter_self,size]; decide
    exact no_single h.unitary xz
  have notTwo : (row M x ∩ row M z).card ≠ 2 := elimination (z := z) h.unitary xy same size (fun c hc => h.lc c (h.rows x hx hc))
  have e := eq_of_subset_of_card_le (show row M x ∩ row M z ⊆ row M x from inter_subset_left)
    (show (row M x).card ≤ (row M x ∩ row M z).card by omega)
  exact fun a ha => (mem_inter.mp (show a ∈ row M x ∩ row M z by rw [e]; exact ha)).2

lemma repeated_eq (hx : x ∈ H) (xy : x ≠ y) (same : row M y = row M x)
    (size : (row M x).card = 3) (ha : a ∈ row M x) (hz : z ∈ col M a) :
    row M z = row M x := by
  have az := transpose.mpr hz
  have ka := h.rows x hx ha
  have sub := h.repeated_sub hx xy same size ⟨a,mem_inter.mpr ⟨ha,az⟩⟩
  apply Subset.antisymm _ sub
  intro b bz
  by_contra bx
  have zh := h.cols a ka hz
  have mem := h.rows z zh bz
  have all : row M z = insert b (row M x) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset bz sub)
    rw [card_insert_of_notMem bx,size]
    exact h.ur z zh
  have must : col M b ⊆ col M a := by
    intro w hw
    have bw := transpose.mpr hw
    by_cases eq : z = w
    · exact eq ▸ hz
    have le := at_least_two h.unitary eq bz bw
    rw [all] at le
    have nonempty : (row M x ∩ row M w).Nonempty := by
      by_contra no
      have small : insert b (row M x) ∩ row M w ⊆ {b} := by
        intro c hc
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hc
        exact mem_singleton.mpr ((mem_insert.mp h₁).resolve_right
          (fun he => no ⟨c,mem_inter.mpr ⟨he,h₂⟩⟩))
      have count := card_le_card small
      rw [card_singleton] at count
      omega
    exact transpose.mp (h.repeated_sub hx xy same size nonempty ha)
  have yb : y ∉ col M b := fun hy => bx (same ▸ transpose.mpr hy)
  have xb : x ∉ insert y (col M b) :=
    fun e => (mem_insert.mp e).elim xy (fun he => bx (transpose.mpr he))
  have count := card_le_card (insert_subset (transpose.mp ha)
    (insert_subset (transpose.mp (show a ∈ row M y by rwa [same])) must))
  rw [card_insert_of_notMem xb,card_insert_of_notMem yb] at count
  have := h.lc b mem
  have := h.uc a ka
  omega

theorem distinct (hx : x ∈ H) (xy : x ≠ y) (size : (row M x).card = 3) :
    row M y ≠ row M x := by
  intro same
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (row M x).card by omega)
  have each (z) (hz : z ∈ col M a) := h.repeated_eq hx xy same size ha hz
  obtain ⟨card,closed⟩ := closed_rectangle h.unitary (I := col M a) (J := row M x)
    (fun z hz => (each z hz).subset) (size.le.trans (h.lc a (h.rows x hx ha)))
  apply h.block (col M a) (row M x) (card.trans size) size each
  intro c hc
  exact Subset.antisymm (closed _ hc) (fun z hz => transpose.mp (by rw [each z hz]; exact hc))

end Window
end Nonclassical.Seven
