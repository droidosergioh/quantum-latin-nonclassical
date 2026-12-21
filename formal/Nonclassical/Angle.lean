module

public import Nonclassical.Family

/-!
# The angle bound for an arbitrary family

For a fixed output i, the competing mass consists of its row and column
indicators and the squared overlaps in every output other than i.
We sum a pointwise inequality over all cells, with corrections at x and y.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ}

/-- The paper's a_x(z). The two indicator functions are the squared overlaps
in the added row and column coordinates. -/
def otherMass (v : Family t n) (i : Fin t) (x z : Cell n) : ℝ :=
  (if x.1 = z.1 then 1 else 0) + (if x.2 = z.2 then 1 else 0) +
  ∑ j ∈ univ.erase i, mass (v j) x z

private lemma count_others (i : Fin t) :
    1 + 1 + (∑ _j ∈ univ.erase i, (1 : ℝ)) = t + 1 := by
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
  ring

namespace IsFamily
variable {v : Family t n} (h : IsFamily v)
include h

lemma otherMass_self (i : Fin t) (x : Cell n) : otherMass v i x x = t + 1 := by
  have self (j : Fin t) : mass (v j) x x = 1 := by
    rw [mass, (h.square j).overlap_self, one_pow]
  simpa only [otherMass, ite_true, self] using count_others i

lemma otherMass_zero (i : Fin t) {x z : Cell n} (hx : x ≠ z)
    (hi : inner ℂ (v i x) (v i z) ≠ 0) : otherMass v i x z = 0 := by
  have hr : x.1 ≠ z.1 := fun e => hi ((h.square i).along_row hx e)
  have hc : x.2 ≠ z.2 := fun e => hi ((h.square i).along_col hx e)
  rw [otherMass, ite_eq_right hr, ite_eq_right hc, zero_add, zero_add]
  apply sum_eq_zero
  intro j hj
  have hz := (h.pair i j (mem_erase.mp hj).1.symm).exclusive hx hi
  simp [mass, overlap, hz]

lemma otherMass_le (i : Fin t) {x z : Cell n} (hx : x ≠ z) :
    otherMass v i x z ≤ 1 := by
  by_cases hit : ∃ j ∈ univ.erase i, inner ℂ (v j x) (v j z) ≠ 0
  · obtain ⟨j,hj,hjz⟩ := hit
    have hr : x.1 ≠ z.1 := fun e => hjz ((h.square j).along_row hx e)
    have hc : x.2 ≠ z.2 := fun e => hjz ((h.square j).along_col hx e)
    rw [otherMass, ite_eq_right hr, ite_eq_right hc, zero_add, zero_add,
      sum_eq_single_of_mem j hj]
    · exact (h.square j).mass_le x z
    · intro k _ hk
      have hz := (h.pair j k hk.symm).exclusive hx hjz
      simp [mass, overlap, hz]
  · have zero : ∑ j ∈ univ.erase i, mass (v j) x z = 0 := by
      apply sum_eq_zero
      intro j hj
      exact not_ne_iff.mp (fun hn => hit ⟨j,hj,mass_ne.mp hn⟩)
    rw [otherMass, zero, add_zero]
    by_cases hr : x.1 = z.1
    · have hc : x.2 ≠ z.2 := fun e => hx (Prod.ext hr e)
      simp [hr,hc]
    · by_cases hc : x.2 = z.2 <;> simp [hr,hc]

/-- Each of the t+1 competitors contributes exactly one. The two cells
here are arbitrary, including the case x = y. -/
theorem sum_mass_other (i : Fin t) (x y : Cell n) :
    ∑ z, mass (v i) x z * otherMass v i y z = t + 1 := by
  have row : ∑ z : Cell n, mass (v i) x z * (if y.1 = z.1 then 1 else 0) = 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [mul_ite, (h.square i).row_mass]
  have col : ∑ z : Cell n, mass (v i) x z * (if y.2 = z.2 then 1 else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [mul_ite, (h.square i).col_mass]
  simp only [otherMass, mul_add, mul_sum, sum_add_distrib]
  rw [row, col, sum_comm, ← count_others i]
  congr 1
  apply sum_congr rfl
  intro j hj
  have e := (h.pair i j (mem_erase.mp hj).1.symm).joint_weight (v i x) (v j y)
  rw [(h.square i).unit, (h.square j).unit, one_pow, mul_one] at e
  exact e

end IsFamily

/-- The part of the x-mass left after accounting for the competitors of y.
It is nonnegative away from y. -/
private def residual (v : Family t n) (i : Fin t) (x y z : Cell n) : ℝ :=
  mass (v i) x z - mass (v i) x z * otherMass v i y z

/-- At each endpoint the two residuals sum to 1 - t c².
Twice the product of the overlaps is 2c. -/
private def correction (t : ℕ) (c : ℝ) : ℝ := 2 * c - 1 + t * c ^ 2

section Estimate
variable {v : Family t n} (h : IsFamily v)
include h

private lemma sum_residual (i : Fin t) (x y : Cell n) :
    ∑ z, residual v i x y z = (n : ℝ) - (t + 1) := by
  simp only [residual, sum_sub_distrib, (h.square i).total_mass, h.sum_mass_other]

private lemma residual_nonneg (i : Fin t) (x : Cell n) {y z : Cell n} (hy : y ≠ z) :
    0 ≤ residual v i x y z :=
  sub_nonneg.mpr (mul_le_of_le_one_right (mass_nonneg _ _ _) (h.otherMass_le i hy))

/-- Off the two endpoints, either the product is zero or both competing
masses vanish and the estimate is just 2ab ≤ a² + b². -/
private lemma away (i : Fin t) {x y z : Cell n} (hx : x ≠ z) (hy : y ≠ z) :
    2 * (overlap (v i) x z * overlap (v i) y z) ≤
      residual v i x y z + residual v i y x z := by
  have hn := add_nonneg (residual_nonneg h i x hy) (residual_nonneg h i y hx)
  by_cases a : inner ℂ (v i x) (v i z) = 0
  · simpa [overlap, a] using hn
  by_cases b : inner ℂ (v i y) (v i z) = 0
  · simpa [overlap, b] using hn
  rw [residual, residual, h.otherMass_zero i hx a, h.otherMass_zero i hy b,
    mul_zero, mul_zero, sub_zero, sub_zero, mass, mass]
  linarith only [sq_nonneg (overlap (v i) x z - overlap (v i) y z)]

private lemma pointwise (i : Fin t) {x y : Cell n} (hxy : x ≠ y)
    (hne : inner ℂ (v i x) (v i y) ≠ 0) (z : Cell n) :
    2 * (overlap (v i) x z * overlap (v i) y z) ≤
      residual v i x y z + residual v i y x z +
        (if x = z then correction t (overlap (v i) x y) else 0) +
        (if y = z then correction t (overlap (v i) x y) else 0) := by
  by_cases hx : x = z
  · subst z
    have hne' : inner ℂ (v i y) (v i x) ≠ 0 := fun e => hne (inner_eq_zero_symm.mp e)
    rw [ite_eq_left (rfl : x = x), ite_eq_right hxy.symm, residual, residual,
      h.otherMass_zero i hxy.symm hne', h.otherMass_self, mass, mass,
      (h.square i).overlap_self, overlap_symm _ y x, correction]
    exact le_of_eq (by ring)
  by_cases hy : y = z
  · subst z
    rw [ite_eq_right hxy, ite_eq_left (rfl : y = y), residual, residual,
      h.otherMass_self, h.otherMass_zero i hxy hne, mass, mass,
      (h.square i).overlap_self, correction]
    exact le_of_eq (by ring)
  rw [ite_eq_right hx, ite_eq_right hy, add_zero, add_zero]
  exact away h i hx hy

/-- The angle estimate without division. No hypothesis about any other
ray of this square, or the classicality of any output, is needed. -/
theorem angle_mul (i : Fin t) (x y : Cell n)
    (hd : ray (v i x) ≠ ray (v i y)) (hne : inner ℂ (v i x) (v i y) ≠ 0) :
    overlap (v i) x y * t ≤ (n : ℝ) - t - 2 := by
  have hxy : x ≠ y := fun he => hd (by rw [he])
  have e := sum_le_sum (s := univ) (fun z _ => pointwise h i hxy hne z)
  simp only [← mul_sum, sum_add_distrib, sum_residual h, sum_ite_eq, mem_univ,
    ite_true, correction] at e
  have lower := (h.square i).resolution x y
  have factored : 0 ≤ (1 - overlap (v i) x y) *
      ((n : ℝ) - t - 2 - overlap (v i) x y * t) := by
    linarith only [e, lower]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left
    (sub_pos.mpr ((h.square i).overlap_lt hd))).mp factored)

/-- Angle bound for any two distinct nonorthogonal rays in the same output.
Having selected i : Fin t already implies t > 0. -/
theorem angle (i : Fin t) (x y : Cell n)
    (hd : ray (v i x) ≠ ray (v i y)) (hne : inner ℂ (v i x) (v i y) ≠ 0) :
    0 < ‖inner ℂ (v i x) (v i y)‖ ∧
    ‖inner ℂ (v i x) (v i y)‖ ≤ ((n : ℝ) - t - 2) / t := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast i.pos
  exact ⟨norm_pos_iff.mpr hne, (le_div_iff₀ ht).mpr (angle_mul h i x y hd hne)⟩

end Estimate
end Nonclassical
