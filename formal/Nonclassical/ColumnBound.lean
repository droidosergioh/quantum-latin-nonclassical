module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Star.Real

/-!
# A uniform column bound on determinants

Apply arithmetic-geometric mean to the nonnegative eigenvalues of the
Gram matrix. The uniform version is enough for all incidence minors.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
open scoped Matrix
variable {I : Type*} [Fintype I]

lemma prod_bound (f : I → ℝ) (nn : ∀ i, 0 ≤ f i) {b : ℝ} (pos : 0 < b)
    (bound : ∑ i, f i ≤ Fintype.card I * b) :
    ∏ i, f i ≤ b ^ Fintype.card I := by
  have cmp (i) : f i ≤ b * Real.exp (f i / b - 1) := by
    have e : f i / b ≤ Real.exp (f i / b - 1) := by
      simpa using Real.add_one_le_exp (f i / b - 1)
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp e
  have sum : ∑ i, (f i / b - 1) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
      sub_nonpos,div_le_iff₀ pos]
    exact bound
  calc
    _ ≤ ∏ i, (b * Real.exp (f i / b - 1)) :=
      prod_le_prod₀ (fun i _ => nn i) (fun i _ => cmp i)
    _ = b ^ Fintype.card I * Real.exp (∑ i, (f i / b - 1)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Real.exp_sum]
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg pos.le _) (Real.exp_le_one_iff.mpr sum)

variable [DecidableEq I]

theorem det_sq_bound (M : Matrix I I ℝ) {b : ℝ} (pos : 0 < b)
    (cols : ∀ j, ∑ i, M i j ^ 2 ≤ b) :
    M.det ^ 2 ≤ b ^ Fintype.card I := by
  have psd : (Mᵀ * M).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  have trace : (Mᵀ * M).trace ≤ Fintype.card I * b := by
    have e := sum_le_sum (s := (univ : Finset I)) (fun j _ => cols j)
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
      sq,sum_const,card_univ,nsmul_eq_mul] using e
  have det := psd.isHermitian.det_eq_prod_eigenvalues
  rw [psd.isHermitian.trace_eq_sum_eigenvalues] at trace
  simp only [RCLike.ofReal_real_eq_id,id_eq] at trace det
  rw [Matrix.det_mul,Matrix.det_transpose,← sq] at det
  exact det.le.trans (prod_bound _ psd.eigenvalues_nonneg pos trace)

theorem integer_det_sq_bound (M : Matrix I I ℤ) {b : ℕ} (pos : 0 < b)
    (cols : ∀ j, ∑ i, (M i j : ℝ) ^ 2 ≤ b) :
    M.det.natAbs ^ 2 ≤ b ^ Fintype.card I := by
  have e := det_sq_bound (M.map (fun x => (x : ℝ))) (b := (b : ℝ))
    (by exact_mod_cast pos) cols
  rw [← Int.cast_det,← sq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at e
  exact_mod_cast e

end Nonclassical.Incidence
