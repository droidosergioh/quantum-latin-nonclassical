import Nonclassical.StrictSets
import Nonclassical.SevenByDeletion
import Nonclassical.FlatChecks

/-! Independent statements of sec:seven and of the combined family and set conclusions. -/

namespace Nonclassical.Checks
open Finset
open scoped TensorProduct

variable {n t : ℕ}

theorem no_flat_seven_check (A : Fin 4 → Fin 7 × Fin 7 → Fin 7)
    (s : Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7))
    (oa : ∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z)))
    (unit : ∀ z, ‖s z‖ = 1)
    (bases : ∀ j a, Full (fun z : {z // A j z = a} => s z.val))
    (half : ∀ x y, (∀ j, A j y ≠ A j x) → ‖inner ℂ (s x) (s y)‖ = 1/2) : False := by
  apply Seven.no_flat (A := A) (s := s)
  apply (flat_data_check A s (by decide : 0 < 2)).mpr
  exact ⟨by decide,oa,unit,bases,by simpa only [Nat.cast_ofNat] using half⟩

theorem seven_check (v : Fin 3 → Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7))
    (h : Conditions v) :
    ∀ i r u, Set.range (fun c => Submodule.span ℂ {v i (r,c)}) =
      Set.range (fun c => Submodule.span ℂ {v i (u,c)}) := by
  have f := (family_iff v).mpr h
  exact fun i => (classical_iff_rows (f.square i)).mp
    (f.classical_labels_iff.mp (analytic_seven f) i)

theorem seven_deletion_check (v : Fin 3 → Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7))
    (h : Conditions v) :
    ∀ i, (Set.range (fun z => Submodule.span ℂ {v i z})).ncard = 7 := by
  have f := (family_iff v).mpr h
  exact fun i => (f.square i).classical_count.mp (f.classical_labels_iff.mp
    (analytic_seven_deletion f) i)

theorem seven_upper_check (v : Fin t → Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7))
    (h : Conditions v) (one : ∃ i, 7 < (Set.range (fun z => Submodule.span ℂ {v i z})).ncard) :
    t ≤ 2 := by
  have f := (family_iff v).mpr h
  obtain ⟨i,hi⟩ := one
  exact seven_upper f ⟨i,(f.square i).nonclassical_count.mpr hi⟩

theorem ray_count_check (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n))
    (rows : ∀ r, Full (fun c => s (r,c))) (cols : ∀ c, Full (fun r => s (r,c))) :
    (∃ r u, Set.range (fun c => Submodule.span ℂ {s (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {s (u,c)})) ↔
      n < (Set.range (fun z => Submodule.span ℂ {s z})).ncard := by
  have hs : IsSquare s := ⟨fun r => (basis_iff _).mpr (rows r),fun c => (basis_iff _).mpr (cols c)⟩
  exact hs.nonclassical_count

theorem four_deficit_check (hn : 7 ≤ n) (le : n-4 ≤ t)
    (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : Conditions v) :
    ∃ (U : Fin t → EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (L : Fin t → Fin n × Fin n → Fin n) (a : Fin t → Fin n × Fin n → ℂ),
      (∀ i r, Function.Bijective (fun c => L i (r,c))) ∧
      (∀ i c, Function.Bijective (fun r => L i (r,c))) ∧
      (∀ i j, i ≠ j → Function.Bijective (fun x => (L i x,L j x))) ∧
      (∀ i x, ‖a i x‖ = 1) ∧
      ∀ i x, U i (v i x) = a i x • EuclideanSpace.single (L i x) (1 : ℂ) := by
  obtain ⟨B,L,a,e,p⟩ := four_deficit hn le ((family_iff v).mpr h)
  refine ⟨fun i => (B i).repr,L,a,fun i => (e i).latin.row,fun i => (e i).latin.col,
    p,fun i => (e i).phase,fun i x => ?_⟩
  rw [(e i).entry x,LinearIsometryEquiv.map_smul,(B i).repr_self]

def SetConditions (S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n))) : Prop :=
  (∀ a ∈ S, ∀ r, Full (fun c => a (r,c))) ∧ (∀ a ∈ S, ∀ c, Full (fun r => a (r,c))) ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Full (fun z =>
    (TensorProduct.tmul ℂ (a z) (b z) :
      EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin n)))

theorem set_conditions_check (S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n))) :
    SetConditions S ↔ (∀ a ∈ S, IsSquare a) ∧ S.Pairwise IsOrthogonal := by
  constructor
  · rintro ⟨rows,cols,pair⟩
    exact ⟨fun a ha => ⟨fun r => (basis_iff _).mpr (rows a ha r),
      fun c => (basis_iff _).mpr (cols a ha c)⟩,
      fun a ha b hb ne => (basis_iff _).mpr (pair a ha b hb ne)⟩
  · rintro ⟨sq,pair⟩
    exact ⟨fun a ha r => (basis_iff _).mp ((sq a ha).row r),
      fun a ha c => (basis_iff _).mp ((sq a ha).col c),
      fun _ ha _ hb ne => (basis_iff _).mp (pair ha hb ne)⟩

theorem strict_set_check (S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n)))
    (h : SetConditions S)
    (one : ∃ a ∈ S, n < (Set.range (fun z => Submodule.span ℂ {a z})).ncard) :
    let b := n-S.ncard
    let q := ⌊Real.sqrt (b : ℝ)⌋₊
    S.Finite ∧ S.ncard+2 < n ∧
      (S.ncard : ℝ)/((b : ℝ)-2) ≤ max (q : ℝ) (((b : ℝ)-1)/q-1) ∧
      S.ncard^2 < b*(b-2)^2 := by
  obtain ⟨hs,hp⟩ := (set_conditions_check S).mp h
  intro b q
  unfold q
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact strict_cardinality hs hp one

theorem four_deficit_set_check (S : Set (Fin n × Fin n → EuclideanSpace ℂ (Fin n)))
    (h : SetConditions S) (hn : 7 ≤ n) (le : ↑(n-4 : ℕ) ≤ S.encard) :
    ∀ a ∈ S, (Set.range (fun z => Submodule.span ℂ {a z})).ncard = n := by
  obtain ⟨hs,hp⟩ := (set_conditions_check S).mp h
  exact fun a ha => (hs a ha).classical_count.mp (four_deficit_encard hn le hs hp a ha)

theorem seven_set_check (S : Set (Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7)))
    (h : SetConditions S)
    (one : ∃ a ∈ S, 7 < (Set.range (fun z => Submodule.span ℂ {a z})).ncard) :
    S.encard ≤ 2 := by
  obtain ⟨hs,hp⟩ := (set_conditions_check S).mp h
  obtain ⟨a,ha,hi⟩ := one
  exact seven_encard hs hp ⟨a,ha,(hs a ha).nonclassical_count.mpr hi⟩

end Nonclassical.Checks

#print axioms Nonclassical.Seven.eleven
#print axioms Nonclassical.Seven.triple_line
#print axioms Nonclassical.Seven.contradiction_of_pair
#print axioms Nonclassical.Seven.no_flat

#print axioms Nonclassical.Seven.all_retained
#print axioms Nonclassical.Seven.uniform_by_deletion
#print axioms Nonclassical.Seven.impossible_by_deletion
#print axioms Nonclassical.analytic_seven_deletion

#print axioms Nonclassical.analytic_seven
#print axioms Nonclassical.seven_upper
#print axioms Nonclassical.four_deficit
#print axioms Nonclassical.four_deficit_exact
#print axioms Nonclassical.five_gap
#print axioms Nonclassical.four_deficit_set
#print axioms Nonclassical.seven_set

#print axioms Nonclassical.row_subset_rays
#print axioms Nonclassical.IsSquare.count_row
#print axioms Nonclassical.IsSquare.classical_count
#print axioms Nonclassical.IsSquare.nonclassical_count
#print axioms Nonclassical.finite_of_nonclassical
#print axioms Nonclassical.strict_cardinality
#print axioms Nonclassical.four_deficit_encard
#print axioms Nonclassical.seven_encard

#print axioms Nonclassical.Checks.no_flat_seven_check
#print axioms Nonclassical.Checks.seven_check
#print axioms Nonclassical.Checks.seven_deletion_check
#print axioms Nonclassical.Checks.seven_upper_check
#print axioms Nonclassical.Checks.ray_count_check
#print axioms Nonclassical.Checks.four_deficit_check
#print axioms Nonclassical.Checks.SetConditions
#print axioms Nonclassical.Checks.set_conditions_check
#print axioms Nonclassical.Checks.strict_set_check
#print axioms Nonclassical.Checks.four_deficit_set_check
#print axioms Nonclassical.Checks.seven_set_check
