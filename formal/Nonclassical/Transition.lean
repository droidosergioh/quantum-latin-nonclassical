module

public import Nonclassical.Family
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary transitions between grid rows

The matrix entries are complex inner products. Both orders of unitarity
are used. In particular two distinct rows cannot meet at just one column.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset

namespace Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}

def row (M : Matrix ι ι ℂ) (i : ι) : Finset ι := by
  classical
  exact univ.filter (fun a => M i a ≠ 0)

def col (M : Matrix ι ι ℂ) (a : ι) : Finset ι := by
  classical
  exact univ.filter (fun i => M i a ≠ 0)

omit [DecidableEq ι] in
lemma mem_row {i a : ι} : a ∈ row M i ↔ M i a ≠ 0 := by
  classical
  simp [row]

omit [DecidableEq ι] in
lemma mem_col {i a : ι} : i ∈ col M a ↔ M i a ≠ 0 := by
  classical
  simp [col]

omit [DecidableEq ι] in
lemma transpose {i a : ι} : a ∈ row M i ↔ i ∈ col M a :=
  mem_row.trans mem_col.symm

lemma incidences (M : Matrix ι ι ℂ) (I J : Finset ι) :
    ∑ i ∈ I, (J ∩ row M i).card = ∑ a ∈ J, (I ∩ col M a).card := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ a ∈ J, if a ∈ row M i then 1 else 0 := by
      simp only [sum_boole,filter_mem_eq_inter,Nat.cast_id]
    _ = ∑ a ∈ J, ∑ i ∈ I, if i ∈ col M a then 1 else 0 := by
      rw [sum_comm]
      simp only [transpose]
    _ = _ := by simp only [sum_boole,filter_mem_eq_inter,Nat.cast_id]

variable (h : M ∈ Matrix.unitaryGroup ι ℂ)
include h

lemma dot (i k : ι) :
    ∑ a, M i a * star (M k a) = if i = k then 1 else 0 := by
  have e := congrArg (fun N : Matrix ι ι ℂ => N i k) (Matrix.mem_unitaryGroup_iff.mp h)
  simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.one_apply] using e

lemma row_norm (i : ι) : ∑ a, ‖M i a‖ ^ 2 = 1 := by
  have e := dot h i i
  rw [ite_eq_left rfl] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← e]
  simp only [Complex.ofReal_pow,← starRingEnd_apply,Complex.mul_conj']

lemma col_norm (a : ι) : ∑ i, ‖M i a‖ ^ 2 = 1 := by
  have e := congrArg (fun N : Matrix ι ι ℂ => N a a) (Matrix.mem_unitaryGroup_iff'.mp h)
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.one_apply,ite_true] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← e]
  simp only [Complex.ofReal_pow,← starRingEnd_apply,Complex.conj_mul']

lemma dot_inter {i k : ι} (hi : i ≠ k) :
    ∑ a ∈ row M i ∩ row M k, M i a * star (M k a) = 0 := by
  have e := dot h i k
  rw [ite_eq_right hi] at e
  rw [← e]
  apply sum_subset (subset_univ _)
  intro a _ ha
  by_contra hn
  exact ha (mem_inter.mpr ⟨mem_row.mpr (left_ne_zero_of_mul hn),
    mem_row.mpr (star_ne_zero.mp (right_ne_zero_of_mul hn))⟩)

theorem no_single {i k : ι} (hi : i ≠ k) : (row M i ∩ row M k).card ≠ 1 := by
  intro one
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have mem : a ∈ row M i ∩ row M k := by rw [ha]; exact mem_singleton_self _
  have e := dot_inter h hi
  rw [ha, sum_singleton] at e
  exact mul_ne_zero (mem_row.mp (mem_inter.mp mem).1)
    (star_ne_zero.mpr (mem_row.mp (mem_inter.mp mem).2)) e

lemma meet_two {i k a : ι} (hi : (row M i).card = 3)
    (hai : a ∈ row M i) (hak : a ∈ row M k) : 2 ≤ (row M i ∩ row M k).card := by
  by_cases ik : i = k
  · rw [← ik, inter_self, hi]
    decide
  have pos := card_pos.mpr (show (row M i ∩ row M k).Nonempty from
    ⟨a,mem_inter.mpr ⟨hai,hak⟩⟩)
  have ne := no_single h ik
  omega

end Transition

variable {n : ℕ} {s : Square n}

def transition (s : Square n) (r q : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun a b => inner ℂ (s (r,a)) (s (q,b)))

theorem IsSquare.transition_unitary (hs : IsSquare s) (r q : Fin n) :
    transition s r q ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext a b
  obtain ⟨B,hB⟩ := hs.row q
  obtain ⟨A,hA⟩ := hs.row r
  have e := B.sum_inner_mul_inner (s (r,a)) (s (r,b))
  have g := orthonormal_iff_ite.mp A.orthonormal a b
  rw [hB] at e
  rw [hA] at g
  rw [Matrix.mul_apply,Matrix.one_apply,← g,← e]
  apply sum_congr rfl
  intro c _
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  simp only [transition,Matrix.of_apply,← starRingEnd_apply,inner_conj_symm]

lemma transition_row (s : Square n) (r q a : Fin n) :
    Transition.row (transition s r q) a = support s (r,a) q := by
  ext b
  rw [Transition.mem_row,mem_support]
  rfl

lemma transition_col (s : Square n) (r q b : Fin n) :
    Transition.col (transition s r q) b = support s (q,b) r := by
  ext a
  rw [Transition.mem_col,mem_support,transition,Matrix.of_apply]
  exact not_congr inner_eq_zero_symm

end Nonclassical
