import Nonclassical.LowerBounds
import Nonclassical.EightMaximumChecks

/-! Inspect the lower bounds in the independent formulation using actual sets
of squares, tensor products and subspaces. -/

namespace Nonclassical.Checks

theorem seven_maximum_check :
    IsGreatest {k : ℕ | ∃ S : Set (Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7)), S.encard = k ∧
      SetConditions S ∧ ∃ a ∈ S, 7 < (Set.range (fun z => Submodule.span ℂ {a z})).ncard} 2 :=
  ⟨sizes_check.mp seven_maximum.1,fun _ h => seven_maximum.2 (sizes_check.mpr h)⟩

open Nonclassical.Incidence in
theorem nine_maximum_check (R : Fin 371 → Table 5 9)
    (bound : Nat.card (Species 5 9) ≤ 371) (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (tests : ∀ i, OnLine (R i) (0,0) (FullRank (ZMod 5) (R i))) :
    IsGreatest {k : ℕ | ∃ S : Set (Fin 9 × Fin 9 → EuclideanSpace ℂ (Fin 9)), S.encard = k ∧
      SetConditions S ∧ ∃ a ∈ S, 9 < (Set.range (fun z => Submodule.span ℂ {a z})).ncard} 3 := by
  have result := nine_maximum_of_catalogue R bound legal different tests
  exact ⟨sizes_check.mp result.1,fun _ h => result.2 (sizes_check.mpr h)⟩

theorem prime_power_lower_check {n : ℕ} (p : IsPrimePow n) (large : 4 ≤ n) :
    ∃ S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n)), S.encard = (↑(n/2 - 1) : ENat) ∧
      SetConditions S ∧ ∃ a ∈ S, n < (Set.range (fun z => Submodule.span ℂ {a z})).ncard :=
  sizes_check.mp (prime_power_lower p large)

theorem precise_rays_check {n : ℕ} (p : IsPrimePow n) (large : 4 ≤ n) (j : ℕ)
    (pos : 0 < j) (le : j ≤ n/2) :
    ∃ v : Fin (n/2-1) → Fin n × Fin n → EuclideanSpace ℂ (Fin n), Conditions v ∧
      ∃ i, (Set.range (fun z => Submodule.span ℂ {v i z})).ncard =
        if n % 2 = 0 then n + 2*j else n^2 := by
  let i : Fin (n/2-1) := ⟨0,by omega⟩
  obtain ⟨v,h,_,_,count⟩ := p_lower p large i j pos le
  exact ⟨v,(family_iff v).mp h,i,count⟩

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.FieldLines.oa
#print axioms Nonclassical.Incidence.FieldLines.transversals
#print axioms Nonclassical.Incidence.FieldLines.plan
#print axioms Nonclassical.Incidence.FieldLines.half
#print axioms Nonclassical.Incidence.FieldLines.even_array
#print axioms Nonclassical.Incidence.FieldLines.even_completion
#print axioms Nonclassical.Incidence.FieldLines.square_count
#print axioms Nonclassical.Incidence.FieldLines.part_perm
#print axioms Nonclassical.Incidence.FieldLines.phi_separates
#print axioms Nonclassical.Incidence.FieldLines.maximal
#print axioms Nonclassical.Incidence.FieldLines.orthogonal
#print axioms Nonclassical.Incidence.FieldLines.odd_completion
#print axioms Nonclassical.prime_power_completion
#print axioms Nonclassical.p_lower
#print axioms Nonclassical.prime_power_lower
#print axioms Nonclassical.seven_maximum
#print axioms Nonclassical.nine_lower
#print axioms Nonclassical.nine_maximum_of_catalogue
#print axioms Nonclassical.Checks.seven_maximum_check
#print axioms Nonclassical.Checks.prime_power_lower_check
#print axioms Nonclassical.Checks.precise_rays_check
#print axioms Nonclassical.Checks.nine_maximum_check
