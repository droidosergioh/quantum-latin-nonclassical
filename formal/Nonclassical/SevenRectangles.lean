module

public import Nonclassical.SevenTransitions

/-! # The 2-(7,4,2) support design and opposite corners -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
variable {s : Square 7} {r p i j a b : Fin 7} {M : Matrix (Fin 7) (Fin 7) ℂ}

lemma support_symm : b ∈ support s (r,a) p ↔ a ∈ support s (p,b) r := by
  rw [mem_support,mem_support]
  exact not_congr inner_eq_zero_symm

lemma row_intersections (u : M ∈ Matrix.unitaryGroup (Fin 7) ℂ)
    (rows : ∀ i, (row M i).card = 4) (cols : ∀ a, (col M a).card = 4)
    (ne : i ≠ j) : (row M i ∩ row M j).card = 2 := by
  have lower (x) (hx : x ∈ univ.erase i) : 2 ≤ (row M i ∩ row M x).card := by
    have le := card_le_univ (row M i ∪ row M x)
    rw [Fintype.card_fin] at le
    have e := card_union_add_card_inter (row M i) (row M x)
    rw [rows,rows] at e
    have := no_single u (mem_erase.mp hx).1.symm
    omega
  have e := incidences M univ (row M i)
  simp only [univ_inter,cols,sum_const,Nat.nsmul_eq_mul,rows] at e
  rw [← sum_erase_add _ _ (mem_univ i),inter_self,rows] at e
  have eq : ∑ _x ∈ univ.erase i, 2 = ∑ x ∈ univ.erase i, (row M i ∩ row M x).card := by
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  exact ((sum_eq_sum_iff_of_le lower).mp eq j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)).symm

lemma opposite_aux {u v w d : ℝ} (pos : 0 < u) (nn : 0 ≤ d) (pv : 0 < v)
    (a : u*w = v*d) (b : u*v = w*d) : u = d := by
  have eq : u^2*v = d^2*v := by
    linear_combination u*b + d*a
  exact (sq_eq_sq₀ pos.le nn).mp (mul_right_cancel₀ pv.ne' eq)

lemma lengths {u v : ℂ} (e : u+v=0) : ‖u‖ = ‖v‖ := by
  rw [eq_neg_of_add_eq_zero_left e,norm_neg]

namespace WeightFour
variable (h : WeightFour s) (hs : IsSquare s)
include h hs

lemma two (rp : r ≠ p) (ij : i ≠ j) :
    (support s (r,i) p ∩ support s (r,j) p).card = 2 := by
  have e := row_intersections (hs.transition_unitary r p)
    (fun a => (congrArg Finset.card (transition_row _ _ _ a)).trans (h _ _ _ rp))
    (fun a => (congrArg Finset.card (transition_col _ _ _ a)).trans (h _ _ _ rp.symm)) ij
  rwa [transition_row,transition_row] at e

lemma rectangle (rp : r ≠ p) (ij : i ≠ j) (ab : a ≠ b)
    (ia : a ∈ support s (r,i) p) (ib : b ∈ support s (r,i) p)
    (ja : a ∈ support s (r,j) p) (jb : b ∈ support s (r,j) p) :
    overlap s (r,i) (p,a) * overlap s (r,j) (p,a) =
      overlap s (r,i) (p,b) * overlap s (r,j) (p,b) := by
  have eq := pair_exhausts (h.two hs rp ij).le (mem_inter.mpr ⟨ia,ja⟩)
    (mem_inter.mpr ⟨ib,jb⟩) ab
  have dot := Strict.row_sum hs (r,i) (r,j) p
  have ne : (r,i) ≠ (r,j) := fun e => ij (congrArg Prod.snd e)
  rw [Strict.onRow,eq,sum_pair ab,hs.along_row ne rfl] at dot
  have e := lengths dot
  rwa [Strict.norm_cross,Strict.norm_cross] at e

theorem opposite (rp : r ≠ p) (ij : i ≠ j) (ab : a ≠ b)
    (ia : a ∈ support s (r,i) p) (ib : b ∈ support s (r,i) p)
    (ja : a ∈ support s (r,j) p) (jb : b ∈ support s (r,j) p) :
    overlap s (r,i) (p,a) = overlap s (r,j) (p,b) := by
  have e := h.rectangle hs rp ij ab ia ib ja jb
  have f := h.rectangle hs rp.symm ab ij (support_symm.mp ia) (support_symm.mp ja)
    (support_symm.mp ib) (support_symm.mp jb)
  rw [overlap_symm s (p,a) (r,i),overlap_symm s (p,b) (r,i),
    overlap_symm s (p,a) (r,j),overlap_symm s (p,b) (r,j)] at f
  exact opposite_aux (norm_pos_iff.mpr (mem_support.mp ia)) (overlap_nonneg _ _ _)
    (norm_pos_iff.mpr (mem_support.mp ib)) e f

lemma pair_row (rp : r ≠ p) (ab : a ≠ b)
    (ia : a ∈ support s (r,i) p) (ib : b ∈ support s (r,i) p) :
    ∃ j, i ≠ j ∧ support s (r,i) p ∩ support s (r,j) p = {a,b} := by
  have two := h.two hs rp.symm ab
  obtain ⟨j,hj,ji⟩ := exists_mem_ne
    (show 1 < (support s (p,a) r ∩ support s (p,b) r).card by omega) i
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  exact ⟨j,ji.symm,pair_exhausts (h.two hs rp ji.symm).le
    (mem_inter.mpr ⟨ia,support_symm.mp ja⟩) (mem_inter.mpr ⟨ib,support_symm.mp jb⟩) ab⟩

end WeightFour
end Nonclassical.Seven
