module

public import Nonclassical.Transition

/-!
# A column cannot meet four rows of weight three

The argument applies to any finite square complex unitary matrix all of
whose columns have at least three nonzero entries.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
namespace Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}

/-- Restricting three rows to the same two coordinates cannot give three
pairwise orthogonal vectors with both coordinates nonzero. -/
private lemma two_coordinates {a b c d e f : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (ac : a * star c + b * star d = 0)
    (ae : a * star e + b * star f = 0)
    (ce : c * star e + d * star f = 0) : False := by
  have det : a * d = b * c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a * d - b * c) * star e = 0 from ?_)).resolve_right
      (star_ne_zero.mpr he)
    calc
      _ = d * (a * star e + b * star f) - b * (c * star e + d * star f) := by ring
      _ = 0 := by rw [ae,ce,mul_zero,mul_zero,sub_zero]
  have z : b * (c * star c + d * star d) = 0 := by
    calc
      _ = b * c * star c + b * d * star d := by ring
      _ = (a * star c + b * star d) * d := by rw [← det]; ring
      _ = 0 := by rw [ac, zero_mul]
  have g := (mul_eq_zero.mp z).resolve_left hb
  simp only [← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero] at g
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hc)) (sq_nonneg ‖d‖)).ne' g

variable (h : M ∈ Matrix.unitaryGroup ι ℂ)
include h

private lemma no_triple {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (size : (row M i ∩ row M j).card = 2)
    (p : row M i ∩ row M k = row M i ∩ row M j)
    (q : row M j ∩ row M k = row M i ∩ row M j) : False := by
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp size
  have ab1 := dot_inter h ij
  have ab2 := dot_inter h ik
  have ab3 := dot_inter h jk
  rw [e,sum_pair ab] at ab1
  rw [p,e,sum_pair ab] at ab2
  rw [q,e,sum_pair ab] at ab3
  have mb : b ∈ row M i ∩ row M j := by rw [e]; simp
  have ma : a ∈ row M j ∩ row M k := by rw [q,e]; simp
  exact two_coordinates (mem_row.mp (mem_inter.mp mb).1) (mem_row.mp (mem_inter.mp ma).1)
    (mem_row.mp (mem_inter.mp ma).2) ab1 ab2 ab3

/-- Two distinct supports of size three through a common column use
four letters. A further row through the column cannot add a fifth. -/
lemma four_letters {I : Finset ι} {a : ι} (ha : ∀ i ∈ I, a ∈ row M i)
    (hw : ∀ i ∈ I, (row M i).card = 3) (hne : I.Nonempty) :
    ∃ J : Finset ι, J.card ≤ 4 ∧ a ∈ J ∧ ∀ i ∈ I, row M i ⊆ J := by
  obtain ⟨i,hi⟩ := hne
  by_cases same : ∀ k ∈ I, row M k = row M i
  · exact ⟨row M i, by rw [hw i hi]; decide, ha i hi, fun k hk => (same k hk).subset⟩
  push Not at same
  obtain ⟨j,hj,hji⟩ := same
  have ij : i ≠ j := by rintro rfl; exact hji rfl
  have inter := meet_two h (hw i hi) (ha i hi) (ha j hj)
  have size : (row M i ∩ row M j).card = 2 := by
    by_contra size
    have e : row M i ∩ row M j = row M i :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hw i hi]; omega)
    exact hji (eq_of_subset_of_card_le (e ▸ inter_subset_right (s₁ := row M i) (s₂ := row M j))
      (by rw [hw i hi, hw j hj])).symm
  let J := row M i ∪ row M j
  have card : J.card = 4 := by
    have total := card_union_add_card_inter (row M i) (row M j)
    rw [size, hw i hi, hw j hj] at total
    unfold J
    omega
  refine ⟨J,card.le, mem_union_left _ (ha i hi),?_⟩
  intro k hk
  by_contra out
  have ik : i ≠ k := fun he => out (he ▸ (subset_union_left : row M i ⊆ J))
  have jk : j ≠ k := fun he => out (he ▸ (subset_union_right : row M j ⊆ J))
  have small : (J ∩ row M k).card ≤ 2 := by
    by_contra! big
    have e : J ∩ row M k = row M k :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hw k hk]; omega)
    exact out (e ▸ (inter_subset_left : J ∩ row M k ⊆ J))
  have ki : row M i ∩ row M k = J ∩ row M k :=
    eq_of_subset_of_card_le (inter_subset_inter subset_union_left (Subset.refl _))
      (small.trans (meet_two h (hw i hi) (ha i hi) (ha k hk)))
  have kj : row M j ∩ row M k = J ∩ row M k :=
    eq_of_subset_of_card_le (inter_subset_inter subset_union_right (Subset.refl _))
      (small.trans (meet_two h (hw j hj) (ha j hj) (ha k hk)))
  have p : row M i ∩ row M k = row M i ∩ row M j := by
    apply eq_of_subset_of_card_le
    · refine subset_inter inter_subset_left ?_
      rw [ki, ← kj]
      exact inter_subset_left
    · rw [size]
      exact meet_two h (hw i hi) (ha i hi) (ha k hk)
  exact no_triple h ij ik jk size p (kj.trans (ki.symm.trans p))

/-- If at least as many orthonormal rows as available columns are
supported in a rectangle, it is square and has no incoming entries.
This follows by summing squared moduli in both directions. -/
lemma closed_rectangle {I J : Finset ι} (sub : ∀ i ∈ I, row M i ⊆ J)
    (le : J.card ≤ I.card) :
    I.card = J.card ∧ ∀ a ∈ J, col M a ⊆ I := by
  let f (i : ι) := ∑ a ∈ J, ‖M i a‖ ^ 2
  have inside (i) (hi : i ∈ I) : f i = 1 := by
    rw [← row_norm h i]
    apply sum_subset (subset_univ _)
    intro a _ ha
    have e : M i a = 0 := not_ne_iff.mp (fun hn => ha (sub i hi (mem_row.mpr hn)))
    simp [e]
  have total : ∑ i, f i = (J.card : ℝ) := by
    unfold f
    rw [sum_comm]
    simp [col_norm h]
  have nn (i) : 0 ≤ f i := sum_nonneg (fun _ _ => sq_nonneg _)
  have fI : ∑ i ∈ I, f i = (I.card : ℝ) := by rw [sum_congr rfl inside]; simp
  have size : I.card = J.card := by
    have e := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ I) (fun i _ _ => nn i)
    rw [total,fI] at e
    exact le_antisymm (by exact_mod_cast e) le
  have zero : ∑ i ∈ univ \ I, f i = 0 := by
    rw [sum_sdiff_eq_sub (subset_univ _),total,fI,size,sub_self]
  refine ⟨size,?_⟩
  intro a ha i hi
  by_contra hn
  have z := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i
    (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  have za := (sum_eq_zero_iff_of_nonneg (s := J) (f := fun b => ‖M i b‖ ^ 2)
    (fun _ _ => sq_nonneg _)).mp z a ha
  exact mem_col.mp hi (norm_eq_zero.mp (sq_eq_zero_iff.mp za))

/-- Lemma l:three. A column can meet at most three rows of weight
three when every column has weight at least three. -/
theorem three (columns : ∀ b, 3 ≤ (col M b).card) (a : ι)
    (I : Finset ι) (ha : ∀ i ∈ I, a ∈ row M i)
    (hw : ∀ i ∈ I, (row M i).card = 3) : I.card ≤ 3 := by
  by_contra! big
  obtain ⟨J,le,mem,sub⟩ := four_letters h ha hw (card_pos.mp (by omega))
  obtain ⟨size,closed⟩ := closed_rectangle h sub (by omega)
  have m : I ⊆ col M a := fun i hi => transpose.mp (ha i hi)
  have gt : 3 < (col M a).card := big.trans_le (card_le_card m)
  have count := incidences M I J
  have left (i) (hi : i ∈ I) : (J ∩ row M i).card = 3 := by
    rw [inter_eq_right.mpr (sub i hi),hw i hi]
  have right (b) (hb : b ∈ J) : (I ∩ col M b).card = (col M b).card := by
    rw [inter_eq_right.mpr (closed b hb)]
  rw [sum_congr rfl left, sum_congr rfl right, sum_const, Nat.nsmul_eq_mul, size] at count
  have lt := sum_lt_sum (s := J) (f := fun _ => 3) (g := fun b => (col M b).card)
    (fun b _ => columns b) ⟨a,mem,gt⟩
  rw [sum_const,Nat.nsmul_eq_mul, count] at lt
  exact (lt_irrefl _ lt)

end Transition
end Nonclassical
