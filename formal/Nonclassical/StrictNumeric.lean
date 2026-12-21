module

public import Nonclassical.Strict

/-! # The real comparison and a directly evaluable integer bound -/

@[expose] public section

namespace Nonclassical

/-- At every nonsquare the rounded right side is strictly smaller than √b. -/
theorem Strict.max_lt_sqrt {b : ℕ} (big : 2 < b) (nsq : ¬ ∃ k : ℕ, b = k^2) :
    max (b.sqrt : ℝ) (((b : ℝ)-1)/b.sqrt-1) < Real.sqrt b := by
  have pos : 0 < (b.sqrt : ℝ) := by
    exact_mod_cast (show 1 ≤ b.sqrt from Nat.le_sqrt.mpr (by omega))
  have small : (b.sqrt : ℝ) < Real.sqrt b :=
    Real.lt_sqrt_of_sq_lt (by
      exact_mod_cast lt_of_le_of_ne (Nat.sqrt_le' b) (fun e => nsq ⟨_,e.symm⟩))
  have big' := Real.real_sqrt_lt_nat_sqrt_succ (a := b)
  refine max_lt small (sub_lt_iff_lt_add.mpr ((div_lt_iff₀ pos).mpr ?_))
  have upper := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr big')
    (Real.sqrt_pos.mpr (show 0 < (b : ℝ) by positivity))
  linarith only [upper,big',Real.sq_sqrt (show 0 ≤ (b : ℝ) by positivity)]

/-- The gap form, with real division and the literal floor from t:strict. -/
theorem strict_real {n t : ℕ} {v : Family t n} (h : IsFamily v)
    (nc : ∃ i, IsNonclassical (v i)) :
    let b := n-t
    let q := ⌊Real.sqrt b⌋₊
    2 < b ∧ (t : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ)-1)/q-1) ∧
      (t : ℝ) / (b - (2 : ℝ)) < Real.sqrt b := by
  intro b q
  obtain ⟨gap,rounded,strict⟩ := t_strict h nc
  have big : 2 < b := by unfold b; omega
  have p : 0 < (b : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast big)
  refine ⟨big,by unfold q; rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]; exact rounded,?_⟩
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow,div_lt_iff₀ (pow_pos p _)]
  rw [← show ((b-2 : ℕ) : ℝ) = b - (2 : ℝ) by rw [Nat.cast_sub big.le]; norm_num]
  exact_mod_cast strict

/-- For nonsquares take the larger of the two integer caps.
At a square also remove the excluded equality endpoint. -/
def roundedCap (b : ℕ) : ℕ :=
  let q := b.sqrt
  if b = q^2 then q*(b-2)-1 else max (q*(b-2)) (((b-1-q)*(b-2))/q)

theorem integer_bound {n t : ℕ} {v : Family t n} (h : IsFamily v)
    (nc : ∃ i, IsNonclassical (v i)) : t ≤ roundedCap (n-t) := by
  obtain ⟨gap,strict⟩ := strict_upper h nc
  let b := n-t
  let q := b.sqrt
  have big : 2 < b := by unfold b; omega
  have p : 0 < q := Nat.le_sqrt.mpr (by omega)
  change t^2 < b*(b-2)^2 at strict
  change t ≤ if b = q^2 then q*(b-2)-1 else max (q*(b-2)) (((b-1-q)*(b-2))/q)
  split
  · rename_i eq
    have right : t < q*(b-2) := by
      by_contra! no
      have e := Nat.pow_le_pow_left no 2
      rw [mul_pow,← eq] at e
      exact strict.not_ge e
    omega
  rcases rounding_nat h nc with first|second
  · exact le_max_of_le_left first
  apply le_max_of_le_right
  apply (Nat.le_div_iff_mul_le p).mpr
  change q*(n-2) ≤ (b-1)*(b-2) at second
  rw [show n-2 = t+(b-2) by unfold b; omega,Nat.mul_add] at second
  rw [Nat.mul_comm t,Nat.sub_mul]
  omega

end Nonclassical
