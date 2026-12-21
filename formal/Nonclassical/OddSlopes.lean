module

public import Nonclassical.FieldLines
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# A split character table in odd characteristic

On a line of square slope a, replacing every nonzero square k by ak
permutes the coordinates. Each half of the frequencies, with zero
adjoined, has the full field as its set of differences.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.FieldLines
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

theorem square_count (h : ringChar K ≠ 2) :
    (univ.filter (fun x => quadraticChar K x = 1)).card = Fintype.card K / 2 := by
  have two (x : K) :
      2 * (if quadraticChar K x = 1 then (1:ℤ) else 0) =
        1 + quadraticChar K x - (if x = 0 then 1 else 0) := by
    by_cases hz : x = 0
    · simp [hz]
    rcases sq_eq_one_iff.mp (quadraticChar_sq_one hz) with e|e <;> simp [e,hz]
  have total := sum_congr (s₁ := univ) rfl (fun x _ => two x)
  rw [← mul_sum,sum_boole,sum_sub_distrib,sum_add_distrib,quadraticChar_sum_zero h] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,add_zero,sum_ite_eq',mem_univ,ite_true] at total
  have := FiniteField.odd_card_of_char_ne_two h
  omega

def part (a k : K) : K := if quadraticChar K k = 1 then a * k else k

theorem part_perm {a : K} (ha : quadraticChar K a = 1) : Function.Bijective (part a) := by
  have nz : a ≠ 0 := by
    rintro rfl
    simp at ha
  have stable (x : K) : quadraticChar K (part a x) = quadraticChar K x := by
    unfold part
    split <;> simp [map_mul,ha]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro x y he
  have t := congrArg (quadraticChar K) he
  rw [stable,stable] at t
  unfold part at he
  rw [t] at he
  split at he
  · exact mul_left_cancel₀ nz he
  · exact he

def phi (x y k : K) : K := if quadraticChar K k = 1 then y*k else x*k

theorem phi_zero (x y : K) : phi x y 0 = 0 := by simp [phi]

theorem phi_difference (x y u v k : K) :
    phi x y k - phi u v k = phi (x-u) (y-v) k := by
  unfold phi
  split <;> simp [sub_mul]

theorem phi_line (x a k : K) : phi x (a*x) k = x * part a k := by
  unfold phi part
  split <;> ring

omit [Fintype K] [DecidableEq K] in
lemma square_test (h : ringChar K ≠ 2) (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1)
    (b : K) (all : ∀ r : K, ψ (b * r^2) = 1) : b = 0 := by
  have nz : (2 : K) ≠ 0 := fun he => h (CharP.ringChar_of_prime_eq_zero
    Nat.prime_two (by simpa using he))
  have every (t : K) : ψ (b*t) = 1 := by
    have e : b*t = b*((t+1)/2)^2 - b*((t-1)/2)^2 := by field_simp; ring
    rw [e,ψ.map_sub_eq_div,all,all,div_one]
  by_contra hb
  exact nontriv (by simpa [hb] using every b⁻¹)

theorem phi_separates (h : ringChar K ≠ 2) (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1)
    (x y : K) (all : ∀ k, ψ (phi x y k) = 1) : x = 0 ∧ y = 0 := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one h
  have nz : a ≠ 0 := by
    rintro rfl
    simp at ha
  have sq (r : K) (hr : r ≠ 0) : quadraticChar K (r^2) = 1 := by
    rw [map_pow,quadraticChar_sq_one hr]
  constructor
  · have t : x*a = 0 := by
      apply square_test h ψ nontriv
      intro r
      by_cases hr : r = 0
      · simp [hr]
      have ne : quadraticChar K (a*r^2) ≠ 1 := by rw [map_mul,ha,sq r hr]; norm_num
      have aux := all (a*r^2)
      rw [phi,ite_eq_right ne] at aux
      rwa [mul_assoc]
    exact (mul_eq_zero.mp t).resolve_right nz
  · apply square_test h ψ nontriv
    intro r
    by_cases hr : r = 0
    · simp [hr]
    have aux := all (r^2)
    rwa [phi,ite_eq_left (sq r hr)] at aux

end Nonclassical.Incidence.FieldLines
