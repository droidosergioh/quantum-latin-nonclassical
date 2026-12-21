import Nonclassical.TwoAsymptotic
import Nonclassical.Checks

/-!
Independent checks of p:two. The premise counts output indices by the
sets of complex lines occurring on rows. The common support bound may
be any real number, and one error function works for every family.
-/

namespace Nonclassical.Checks
open Filter Asymptotics
variable {n t : ℕ} (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n))

private lemma obtain_two
    (two : 1 < {i : Fin t | ∃ r q : Fin n,
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (q,c)})}.encard) :
    ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j) := by
  obtain ⟨i,hi,j,hj,ne⟩ := Set.one_lt_encard_iff_nontrivial.mp two
  exact ⟨i,j,ne,hi,hj⟩

theorem p_two_check (h : Conditions v)
    (two : 1 < {i : Fin t | ∃ r q : Fin n,
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (q,c)})}.encard) :
    t + 2 < n ∧ 2 * t ^ 2 ≤ (n - t + 1) * (n - t - 2) ^ 2 :=
  p_two ((family_iff v).mpr h) (obtain_two v two)

theorem p_two_width_check (h : Conditions v) (small : 2 * (t + 1) > n)
    (two : 1 < {i : Fin t | ∃ r q : Fin n,
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (q,c)})}.encard)
    {w : ℝ} (hw : ∀ (i : Fin t) (x : Fin n × Fin n) (r : Fin n),
      (∀ c, Submodule.span ℂ {v i x} ≠ Submodule.span ℂ {v i (r,c)}) →
      w ≤ ({c | inner ℂ (v i (r,c)) (v i x) ≠ 0}.ncard : ℝ)) :
    2 * w ≤ (n : ℝ) - t + 1 := by
  have bound (i : Fin t) (x : Cell n) (r : Fin n)
      (miss : ∀ c, ray (v i x) ≠ ray (v i (r,c))) : w ≤ ((support (v i) x r).card : ℝ) := by
    have e : {c | inner ℂ (v i (r,c)) (v i x) ≠ 0} =
        (↑(support (v i) x r) : Set (Fin n)) := by
      ext c
      rw [Set.mem_ofPred,Finset.mem_coe,mem_support]
      exact not_congr inner_eq_zero_symm
    have low := hw i x r miss
    rw [e,Set.ncard_coe_finset] at low
    exact low
  have gap := (p_two_check v h two).1
  have e := p_two_width ((family_iff v).mpr h) small (obtain_two v two) bound
  rw [Nat.cast_sub (by omega : t ≤ n)] at e
  exact e

theorem p_two_explicit_check (h : Conditions v)
    (two : 1 < {i : Fin t | ∃ r q : Fin n,
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (q,c)})}.encard) :
    (t : ℝ) < n - (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) +
      2 * (2 : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
  p_two_explicit ((family_iff v).mpr h) (obtain_two v two)

theorem p_two_asymptotic_check :
    ∃ E : ℕ → ℝ, E =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      ∀ (n t : ℕ) (u : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n)), Conditions u →
        1 < {i : Fin t | ∃ r q : Fin n,
          Set.range (fun c => Submodule.span ℂ {u i (r,c)}) ≠
          Set.range (fun c => Submodule.span ℂ {u i (q,c)})}.encard →
        (t : ℝ) ≤ n - (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + E n := by
  obtain ⟨E,order,bound⟩ := p_two_asymptotic
  exact ⟨E,order,fun n t u h two => bound n t u ((family_iff u).mpr h) (obtain_two u two)⟩

/-- Exact printed form of the common bound, using full complex bases,
the number of outputs, and the number of different row ray sets. -/
theorem deficit_check (h : Conditions v) {c : ℝ}
    (hc : (c = 1 ∧ ∃ (i : Fin t) (r q : Fin n),
      Set.range (fun j => Submodule.span ℂ {v i (r,j)}) ≠
      Set.range (fun j => Submodule.span ℂ {v i (q,j)})) ∨
      (c = 2 ∧ 1 < {i : Fin t | ∃ r q : Fin n,
      Set.range (fun j => Submodule.span ℂ {v i (r,j)}) ≠
      Set.range (fun j => Submodule.span ℂ {v i (q,j)})}.encard)) :
    (t : ℝ) < n - c^(1/3 : ℝ) * (n : ℝ)^(2/3 : ℝ) +
      (2/3 : ℝ) * c^(2/3 : ℝ) * (n : ℝ)^(1/3 : ℝ) - 1 := by
  have pos : 0 < c := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have premise : (c = 1 ∧ ∃ i : Fin t, IsNonclassical (v i)) ∨
      (c = 2 ∧ ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) := by
    rcases hc with one|⟨two,e⟩
    · exact Or.inl one
    · exact Or.inr ⟨two,obtain_two v e⟩
  let u := (Real.sqrt c * n)^(1/3 : ℝ)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have idu : u = c^(1/6 : ℝ) * (n : ℝ)^(1/3 : ℝ) := by
    unfold u
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hn,Real.sqrt_eq_rpow,← Real.rpow_mul pos.le]
    norm_num
  have square : u^2 = c^(1/3 : ℝ) * (n : ℝ)^(2/3 : ℝ) := by
    rw [idu,mul_pow,← Real.rpow_mul_natCast pos.le,← Real.rpow_mul_natCast hn]
    norm_num
  have term : Real.sqrt c*u = c^(2/3 : ℝ) * (n : ℝ)^(1/3 : ℝ) := by
    rw [idu,Real.sqrt_eq_rpow,← mul_assoc,← Real.rpow_add pos]
    norm_num
  have e : (t : ℝ) < n - u^2 + 2*Real.sqrt c*u/3 - 1 :=
    deficit ((family_iff v).mpr h) premise
  rw [square, mul_assoc (2 : ℝ) (Real.sqrt c) u, term] at e
  linarith only [e]

end Nonclassical.Checks

#print axioms Nonclassical.IsSquare.fewer_full
#print axioms Nonclassical.IsFamily.subset_cost
#print axioms Nonclassical.IsFamily.missing_cost
#print axioms Nonclassical.IsFamily.partial_half
#print axioms Nonclassical.IsFamily.common_missing_rows
#print axioms Nonclassical.p_two_width
#print axioms Nonclassical.p_two_gap
#print axioms Nonclassical.p_two
#print axioms Nonclassical.p_two_set
#print axioms Nonclassical.p_two_reduction
#print axioms Nonclassical.p_two_sqrt
#print axioms Nonclassical.p_two_explicit
#print axioms Nonclassical.twoError_isBigO
#print axioms Nonclassical.p_two_asymptotic
#print axioms Nonclassical.Checks.p_two_check
#print axioms Nonclassical.Checks.p_two_width_check
#print axioms Nonclassical.Checks.p_two_explicit_check
#print axioms Nonclassical.Checks.p_two_asymptotic_check

#print axioms Nonclassical.deficit_numeric
#print axioms Nonclassical.deficit

#print axioms Nonclassical.Checks.deficit_check

