import Nonclassical.EightMaximum
import Nonclassical.SevenChecks

/-! Connect the indexed maximum with cardinalities of actual sets and
independently expanded tensor and ray hypotheses. -/

namespace Nonclassical.Checks
variable {n t : ℕ}

theorem distinct_outputs_check
    (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : Conditions v) (hn : 2 ≤ n) :
    Function.Injective v ∧
    ∀ i j, i ≠ j → ∀ (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (a : Fin n × Fin n → ℂ), ¬ ∀ x, U (v i x) = a x • v j x := by
  have f := (family_iff v).mpr h
  exact ⟨f.distinct_outputs hn,fun _ _ ne => f.no_unitary_match hn ne⟩

theorem sizes_check :
    t ∈ nonclassicalSizes n ↔
      ∃ S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n)), S.encard = t ∧
        SetConditions S ∧ ∃ a ∈ S, n < (Set.range (fun z => Submodule.span ℂ {a z})).ncard := by
  rw [sizes_iff_set]
  constructor
  · rintro ⟨S,card,hs,hp,a,ha,nc⟩
    exact ⟨S,card,(set_conditions_check S).mpr ⟨hs,hp⟩,a,ha,(hs a ha).nonclassical_count.mp nc⟩
  · rintro ⟨S,card,h,a,ha,big⟩
    obtain ⟨hs,hp⟩ := (set_conditions_check S).mp h
    exact ⟨S,card,hs,hp,a,ha,(hs a ha).nonclassical_count.mpr big⟩

theorem eight_sizes_check (t : ℕ) :
    (∃ v : Fin t → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), Conditions v ∧
      ∃ i r u, Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
        Set.range (fun c => Submodule.span ℂ {v i (u,c)})) ↔ 0 < t ∧ t ≤ 3 := by
  rw [← eight_sizes]
  exact exists_congr fun v => and_congr (family_iff v).symm Iff.rfl

theorem eight_maximum_check :
    IsGreatest {k : ℕ | ∃ S : Set (Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8)), S.encard = k ∧
      SetConditions S ∧ ∃ a ∈ S, 8 < (Set.range (fun z => Submodule.span ℂ {a z})).ncard} 3 :=
  ⟨sizes_check.mp eight_maximum.1,fun _ h => eight_maximum.2 (sizes_check.mpr h)⟩

end Nonclassical.Checks

#print axioms Nonclassical.IsFamily.separation
#print axioms Nonclassical.IsFamily.no_unitary_match
#print axioms Nonclassical.IsFamily.distinct_outputs
#print axioms Nonclassical.nonclassicalSizes
#print axioms Nonclassical.sizes_iff_set
#print axioms Nonclassical.eight_sizes
#print axioms Nonclassical.eight_maximum
#print axioms Nonclassical.Checks.distinct_outputs_check
#print axioms Nonclassical.Checks.sizes_check
#print axioms Nonclassical.Checks.eight_sizes_check
#print axioms Nonclassical.Checks.eight_maximum_check
