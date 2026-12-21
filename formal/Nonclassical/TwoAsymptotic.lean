module

public import Nonclassical.TwoOutputs
public import Mathlib.Analysis.Asymptotics.Ring

/-!
# Uniform asymptotic bound in p:two

An explicit remainder works for every admissible family at once.
The big-O assertion concerns the upper error term, so it imposes no
lower bound on the number of outputs.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Asymptotics Filter
variable {n t : ℕ} {v : Family t n}

/-- The two inequalities involving square roots from the proof of p:two. -/
theorem p_two_sqrt (h : IsFamily v)
    (two : ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) :
    let b := (n : ℝ) - t
    Real.sqrt 2 * n ≤ Real.sqrt 2 * b + (b - 2) * Real.sqrt (b + 1) ∧
    Real.sqrt 2 * b + (b - 2) * Real.sqrt (b + 1) < (Real.sqrt (b + 1) + 1) ^ 3 := by
  intro b
  obtain ⟨gap,ineq⟩ := p_two h two
  have large : 2 < b := by
    have e : (t : ℝ) + 2 < n := by exact_mod_cast gap
    unfold b
    linarith only [e]
  have bn : 0 ≤ b := by linarith only [large]
  have pos : 0 ≤ b + 1 := by linarith only [large]
  have real : 2 * (t : ℝ) ^ 2 ≤ (b + 1) * (b - 2) ^ 2 := by
    have e : 2 * (t : ℝ) ^ 2 ≤ (((n - t : ℕ) : ℝ) + 1) * ((n - t - 2 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast ineq
    rw [Nat.cast_sub (by omega : 2 ≤ n - t),Nat.cast_sub (by omega : t ≤ n)] at e
    norm_num at e
    exact e
  have bound : Real.sqrt 2 * t ≤ (b - 2) * Real.sqrt (b + 1) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (sub_nonneg.mpr large.le) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt pos]
    exact real.trans_eq (mul_comm _ _)
  constructor
  · have eq : Real.sqrt 2 * n = Real.sqrt 2 * b + Real.sqrt 2 * t := by
      unfold b
      ring
    rw [eq]
    exact add_le_add_right bound _
  · have s := Real.sq_sqrt pos
    have c := congrArg (fun z => z * Real.sqrt (b + 1)) s
    have two_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [s,c,Real.sqrt_nonneg (b + 1),mul_le_mul_of_nonneg_right two_le bn,bn]

/-- A concrete upper error term, valid even before taking a limit. -/
def twoError (n : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)

theorem p_two_explicit (h : IsFamily v)
    (two : ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) :
    (t : ℝ) < n - (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + twoError n := by
  let b := (n : ℝ) - t
  let u := (2 : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg hn _)
  have gap := (p_two h two).1
  have hb : 0 < b := sub_pos.mpr (by exact_mod_cast (show t < n by omega))
  have cube : u ^ 3 = Real.sqrt 2 * n := by
    unfold u
    rw [mul_pow,← Real.rpow_mul_natCast ht,← Real.rpow_mul_natCast hn,Real.sqrt_eq_rpow]
    norm_num
  have square : u ^ 2 = (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    unfold u
    rw [mul_pow,← Real.rpow_mul_natCast ht,← Real.rpow_mul_natCast hn]
    norm_num
  have e := p_two_sqrt h two
  have lt : u < Real.sqrt (b + 1) + 1 := by
    apply (pow_lt_pow_iff_left₀ hu (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
      (by decide : 3 ≠ 0)).mp
    rw [cube]
    exact e.1.trans_lt e.2
  have est : u ^ 2 < b + 2 * u := by
    by_cases small : u ≤ 1
    · linarith only [hb,hu,mul_le_mul_of_nonneg_left small hu]
    · have hlt : u - 1 < Real.sqrt (b + 1) := by linarith only [lt]
      have sq := pow_lt_pow_left₀ hlt (sub_nonneg.mpr (le_of_not_ge small)) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (add_nonneg hb.le zero_le_one)] at sq
      linarith only [sq]
  have error : twoError n = 2 * u := by
    rw [twoError,mul_assoc]
  rw [← square,error]
  unfold b at est
  linarith only [est]

/-- A common explicit error term for one or two nonclassical outputs.
Writing u³ = √c n, the estimate holds already from the nonstrict
inequality c t² ≤ (b + c - 1) (b - 2)², where b = n - t. -/
theorem deficit_numeric {n t c u : ℝ} (hn : 4 ≤ n) (ht : 0 ≤ t) (gap : t + 2 < n)
    (hc : c = 1 ∨ c = 2)
    (bound : c*t^2 ≤ (n-t+c-1)*(n-t-2)^2)
    (hu : 0 ≤ u) (cube : u^3 = Real.sqrt c*n) :
    t < n - u^2 + 2*Real.sqrt c*u/3 - 1 := by
  let a := Real.sqrt c
  let s := Real.sqrt (n-t+c-1)
  let y := u - a/3
  have hc1 : 1 ≤ c := by rcases hc with rfl|rfl <;> norm_num
  have hc2 : c ≤ 2 := by rcases hc with rfl|rfl <;> norm_num
  have a2 : a^2 = c := Real.sq_sqrt (by linarith only [hc1])
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have al : 1 ≤ a := by
    exact (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) ap).mp (by rw [a2]; simpa using hc1)
  have au : a ≤ 3/2 := by
    apply (sq_le_sq₀ ap (by norm_num : (0:ℝ) ≤ 3/2)).mp
    rw [a2]; linarith only [hc2]
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s^2 = n-t+c-1 := Real.sq_sqrt (by linarith only [gap,hc1])
  have sl : 1 ≤ s := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) sp).mp
    rw [s2]; linarith only [gap,hc1]
  have ul : 3/2 ≤ u := by
    by_contra! h
    have le := pow_le_pow_left₀ hu h.le 3
    rw [cube] at le
    have big := mul_le_mul al hn (by norm_num) ap
    change 1*4 ≤ Real.sqrt c*n at big
    linarith only [le,big]
  have yl : 1 ≤ y := by unfold y; linarith only [ul,au]
  have e : a*t ≤ (n-t-2)*s := by
    apply (sq_le_sq₀ (mul_nonneg ap ht)
      (mul_nonneg (by linarith only [gap] : 0 ≤ n-t-2) sp)).mp
    rw [mul_pow,mul_pow,a2,s2,mul_comm ((n-t-2)^2)]
    exact bound
  have uy : y+a/3 = u := by unfold y; ring
  have step : 0 ≤ s^3 + a*s^2 - (c+1)*s - a*(c-1) - (y+a/3)^3 := by
    rw [uy,cube]
    change 0 ≤ s^3 + a*s^2 - (c+1)*s - a*(c-1) - a*n
    linear_combination e - (s+a) * s2
  have cross : 0 < 1-a*(1-4*c/27) := by
    rcases hc with rfl|rfl
    · norm_num [a]
    · have h : a < 27/19 := by
        apply (sq_lt_sq₀ ap (by norm_num : (0:ℝ) ≤ 27/19)).mp
        rw [a2]; norm_num
      linarith only [h]
  have margin : 0 < (1-c/3)*s + c/3*y - a*(1-4*c/27) := by
    have x := mul_le_mul_of_nonneg_left sl (show 0 ≤ 1-c/3 by linarith only [hc2])
    have z := mul_le_mul_of_nonneg_left yl (show 0 ≤ c/3 by linarith only [hc1])
    linarith only [cross,x,z]
  have rem : 0 ≤ 1/2*(s-y)^2*(s+2*y) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [sl,yl])
  have aux : 0 < (3*s/2+a)*(s^2-y^2-8*c/9) := by
    linear_combination step + rem + margin - (y/3+a/27) * a2
  have main := pos_of_mul_pos_right aux (show 0 ≤ 3*s/2+a by linarith only [ap,sl])
  unfold y at main
  rw [s2] at main
  change t < n - u^2 + 2*a*u/3 - 1
  linarith only [main,a2]


/-- The uniform estimate from the family hypotheses, for at least one
or at least two nonclassical outputs. -/
theorem deficit {c : ℝ} (h : IsFamily v)
    (hc : (c = 1 ∧ ∃ i : Fin t, IsNonclassical (v i)) ∨
      (c = 2 ∧ ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j))) :
    let u := (Real.sqrt c * n)^(1/3 : ℝ)
    (t : ℝ) < n - u^2 + 2*Real.sqrt c*u/3 - 1 := by
  intro u
  have data : 0 < t ∧ t + 2 < n ∧ (c = 1 ∨ c = 2) ∧
      c * (t : ℝ)^2 ≤ ((n : ℝ)-t+c-1)*((n : ℝ)-t-2)^2 := by
    rcases hc with ⟨rfl,i,hi⟩|⟨rfl,i,j,ne,hi,hj⟩
    · obtain ⟨gap,ineq⟩ := upper i.pos h ⟨i,hi⟩
      refine ⟨i.pos,gap,Or.inl rfl,?_⟩
      have e : (t : ℝ)^2 ≤ ((n-t : ℕ) : ℝ)*((n-t-2 : ℕ) : ℝ)^2 := by
        exact_mod_cast ineq
      rw [Nat.cast_sub (by omega : 2 ≤ n - t),Nat.cast_sub (by omega : t ≤ n)] at e
      simpa using e
    · obtain ⟨gap,ineq⟩ := p_two h ⟨i,j,ne,hi,hj⟩
      refine ⟨i.pos,gap,Or.inr rfl,?_⟩
      have e : 2*(t : ℝ)^2 ≤ (((n-t : ℕ) : ℝ)+1)*((n-t-2 : ℕ) : ℝ)^2 := by
        exact_mod_cast ineq
      rw [Nat.cast_sub (by omega : 2 ≤ n - t),Nat.cast_sub (by omega : t ≤ n)] at e
      norm_num at e
      rw [show (n : ℝ)-t+2-1 = (n : ℝ)-t+1 by ring]
      exact e
  obtain ⟨ht,gap,choice,ineq⟩ := data
  have pos : 0 ≤ Real.sqrt c*n := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  apply deficit_numeric (by exact_mod_cast (show 4 ≤ n by omega)) (Nat.cast_nonneg _)
    (by exact_mod_cast gap) choice ineq (Real.rpow_nonneg pos _)
  rw [← Real.rpow_mul_natCast pos]
  norm_num

theorem twoError_isBigO :
    twoError =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) :=
  (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop).const_mul_left
    (2 * (2 : ℝ) ^ (1 / 6 : ℝ))

/-- The upper asymptotic in p:two with a single error function over
orders n, chosen before t and the family are quantified. -/
theorem p_two_asymptotic :
    ∃ E : ℕ → ℝ, E =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      ∀ (n t : ℕ) (v : Family t n), IsFamily v →
        (∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) →
        (t : ℝ) ≤ n - (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + E n :=
  ⟨twoError,twoError_isBigO,fun _ _ _ h two => (p_two_explicit h two).le⟩

end Nonclassical

