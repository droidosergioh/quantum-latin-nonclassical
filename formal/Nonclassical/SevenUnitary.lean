module

public import Nonclassical.SevenDesign

/-! # The matrix result without quantum-square hypotheses

Apply the support proof to an entire unitary of order six or seven.
The only combinatorial assumptions are the row and column weights and
the absence of an isolated full three-by-three block.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
open scoped Matrix
variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}

lemma star_unitary (unit : M ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    Mᴴ ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp unit

lemma star_row (M : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) : row Mᴴ i = col M i := by
  ext j
  rw [mem_row,mem_col,Matrix.conjTranspose_apply,star_ne_zero]

lemma star_col (M : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) : col Mᴴ i = row M i := by
  rw [← star_row,Matrix.conjTranspose_conjTranspose]

theorem whole_window (unit : M ∈ Matrix.unitaryGroup (Fin k) ℂ)
    (rows : ∀ i, 3 ≤ (row M i).card ∧ (row M i).card ≤ 4)
    (cols : ∀ i, 3 ≤ (col M i).card ∧ (col M i).card ≤ 4)
    (block : ∀ (I J : Finset (Fin k)), I.card = 3 → J.card = 3 →
      (∀ i ∈ I, row M i = J) → (∀ j ∈ J, col M j = I) → False) :
    Window M univ univ where
  unitary := unit
  rows _ _ := subset_univ _
  cols _ _ := subset_univ _
  lr i _ := (rows i).1
  ur i _ := (rows i).2
  lc j _ := (cols j).1
  uc j _ := (cols j).2
  noOne i j ne := by rw [← star_row,← star_row]; exact no_single (star_unitary unit) ne
  block := block

theorem Window.star (h : Window M univ univ) : Window Mᴴ univ univ := by
  refine whole_window (star_unitary h.unitary) ?_ ?_ ?_
  · intro j
    rw [star_row]
    exact ⟨h.lc j (mem_univ _),h.uc j (mem_univ _)⟩
  · intro i
    rw [star_col]
    exact ⟨h.lr i (mem_univ _),h.ur i (mem_univ _)⟩
  · intro I J si sj rows cols
    simp only [star_row] at rows
    simp only [star_col] at cols
    exact h.block J I sj si cols rows

theorem matrix_six {N : Matrix (Fin 6) (Fin 6) ℂ} (h : Window N univ univ) :
    (triples N univ).card ≤ 2 ∧ (univ.filter fun a => (col N a).card = 3).card ≤ 2 := by
  have large : Large (univ : Finset (Fin 6)) univ := ⟨by simp,by simp,rfl⟩
  exact ⟨h.triple_count large,by simpa only [triples,star_row] using h.star.triple_count large⟩

section Seven
variable {N : Matrix (Fin 7) (Fin 7) ℂ} {i j a b : Fin 7} (h : Window N univ univ)
include h

lemma matrix_four (i : Fin 7) : (row N i).card = 4 := by
  have low := h.lr i (mem_univ _)
  have high := h.ur i (mem_univ _)
  have no : (row N i).card ≠ 3 := h.no_triple (by simp) (by simp) (mem_univ i)
  omega

lemma matrix_four_col (a : Fin 7) : (col N a).card = 4 := by
  rw [← star_row]
  exact matrix_four h.star a

lemma matrix_two (ij : i ≠ j) : (row N i ∩ row N j).card = 2 :=
  row_intersections h.unitary (matrix_four h) (matrix_four_col h) ij

lemma matrix_pair (ab : a ≠ b) (ia : a ∈ row N i) (ib : b ∈ row N i) :
    ∃ j, i ≠ j ∧ row N i ∩ row N j = {a,b} := by
  have two := matrix_two h.star ab
  rw [star_row,star_row] at two
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < (col N a ∩ col N b).card by omega) i
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  exact ⟨j,ji.symm,pair_exhausts (matrix_two h ji.symm).le
    (mem_inter.mpr ⟨ia,transpose.mpr ja⟩) (mem_inter.mpr ⟨ib,transpose.mpr jb⟩) ab⟩

lemma matrix_rectangle (ij : i ≠ j) (ab : a ≠ b)
    (ia : a ∈ row N i) (ib : b ∈ row N i) (ja : a ∈ row N j) (jb : b ∈ row N j) :
    ‖N i a‖ * ‖N j a‖ = ‖N i b‖ * ‖N j b‖ := by
  have eq := pair_exhausts (matrix_two h ij).le (mem_inter.mpr ⟨ia,ja⟩)
    (mem_inter.mpr ⟨ib,jb⟩) ab
  have dot := dot_inter h.unitary ij
  rw [eq,sum_pair ab] at dot
  simpa only [norm_mul,norm_star] using lengths dot

lemma matrix_opposite (ij : i ≠ j) (ab : a ≠ b)
    (ia : a ∈ row N i) (ib : b ∈ row N i) (ja : a ∈ row N j) (jb : b ∈ row N j) :
    ‖N i a‖ = ‖N j b‖ := by
  have flip := matrix_rectangle h.star ab ij
    (by rw [star_row]; exact transpose.mp ia) (by rw [star_row]; exact transpose.mp ja)
    (by rw [star_row]; exact transpose.mp ib) (by rw [star_row]; exact transpose.mp jb)
  simp only [Matrix.conjTranspose_apply,norm_star] at flip
  exact opposite_aux (norm_pos_iff.mpr (mem_row.mp ia)) (norm_nonneg _)
    (norm_pos_iff.mpr (mem_row.mp ib)) (matrix_rectangle h ij ab ia ib ja jb) flip

theorem matrix_modulus (ia : N i a ≠ 0) : ‖N i a‖ = 1/2 := by
  have total : ∑ b ∈ row N i, ‖N i b‖^2 = 1 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) (row_norm h.unitary i)
    intro b _ no
    rw [not_ne_iff.mp (mt mem_row.mpr no)]
    simp
  have each (b) (hb : b ∈ row N i) : ‖N i b‖^2 = ‖N i a‖^2 :=
    congrArg (fun x : ℝ => x^2) (design_equal (row N) (fun j c => ‖N j c‖) (matrix_four h)
      (matrix_two h) (matrix_pair h) (matrix_opposite h) hb (mem_row.mpr ia))
  rw [sum_congr rfl each,sum_const,matrix_four h,nsmul_eq_mul] at total
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mp
  norm_num at total
  linarith only [total]

theorem matrix_seven :
    (∀ i, (row N i).card = 4) ∧ (∀ j, (col N j).card = 4) ∧
      ∀ i j, N i j ≠ 0 → ‖N i j‖ = 1/2 :=
  ⟨matrix_four h,matrix_four_col h,fun _ _ => matrix_modulus h⟩

end Seven
end Nonclassical.Seven
