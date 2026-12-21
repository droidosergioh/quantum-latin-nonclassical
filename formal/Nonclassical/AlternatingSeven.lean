module

public import Nonclassical.ModularLift
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The binary obstruction in seven positions

A four-row determinant is enough for the required even-rank step.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Binary

lemma det_four {K : Type} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K)
    (diag : ∀ i, A i i = 0) (skew : ∀ i j, A i j = - A j i) :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2)^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,diag,zero_mul,mul_zero,zero_add]
  norm_num [Fin.succAbove,Fin.succ,Fin.castSucc,Fin.lt_def,Fin.ext_iff,diag]
  rw [skew 1 0,skew 2 0,skew 3 0,skew 2 1,skew 3 1,skew 3 2]
  ring

lemma alternating_low {ι K : Type} [Fintype ι] [Field K] (M : Matrix ι ι K)
    (diag : ∀ i, M i i = 0) (skew : ∀ i j, M i j = -M j i) (small : M.rank ≤ 3)
    (a b x y : ι) :
    M a b * M x y - M a x * M b y + M a y * M b x = 0 := by
  let e : Fin 4 → ι := ![a,b,x,y]
  have low := (M.rank_submatrix_le e e).trans small
  have zero : (M.submatrix e e).det = 0 := by
    by_contra nz
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at low
    omega
  rw [det_four (M.submatrix e e) (fun j => diag (e j)) (fun j k => skew (e j) (e k))] at zero
  exact sq_eq_zero_iff.mp zero

/-- After one nonzero entry is fixed, all rows of an alternating matrix
of rank at most three are determined by two entries. -/
theorem row_encoding {ι : Type} [Fintype ι] (M : Matrix ι ι (ZMod 2))
    (diag : ∀ i, M i i = 0) (sym : ∀ i j, M i j = M j i)
    (small : M.rank ≤ 3) {a b : ι} (nz : M a b ≠ 0)
    (inj : Function.Injective fun i => M i) : Fintype.card ι ≤ 4 := by
  have skew (i j) : M i j = -M j i := by rw [CharTwo.neg_eq,sym]
  let code (i) := (M a i,M b i)
  have unique : Function.Injective code := by
    intro x z eq
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
    apply inj
    funext y
    have e := alternating_low M diag skew small a b x y
    rw [eq₁,eq₂] at e
    apply mul_left_cancel₀ nz
    exact sub_left_inj.mp (add_right_cancel (e.trans (alternating_low M diag skew small a b z y).symm))
  have le := Fintype.card_le_of_injective code unique
  rw [Fintype.card_prod,ZMod.card] at le
  exact le

theorem impossible {ι : Type} [Fintype ι] (size : Fintype.card ι = 7)
    (M : Matrix ι ι (ZMod 2)) (diag : ∀ i, M i i = 0) (sym : ∀ i j, M i j = M j i)
    (orth : ∀ i j, ∑ k, M i k * M j k = 0) (inj : Function.Injective fun i => M i) :
    False := by
  have zero : M * M = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply,← orth i j]
    exact Finset.sum_congr rfl fun k _ => by rw [sym k j]
  have upper := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  have few : M.rank ≤ 3 := by omega
  have hit : ∃ a b, M a b ≠ 0 := by
    by_contra! no
    obtain ⟨i,_,j,_,ne⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ : Finset ι).card by rw [Finset.card_univ,size]; decide)
    exact ne (inj (funext fun k => (no i k).trans (no j k).symm))
  obtain ⟨a,b,nz⟩ := hit
  have e := row_encoding M diag sym few nz inj
  omega

end Nonclassical.Binary
