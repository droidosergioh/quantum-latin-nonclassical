import Nonclassical.TightArray
import Nonclassical.Checks

/-!
Independent assumptions for the orthogonal arrays of sec:strict and sec:seven.
No particular coordinates are assigned to the original grid.
-/

namespace Nonclassical.Checks
open Finset Incidence

variable {d n t q : ℕ}

def FlatData (A : Fin d → Fin n × Fin n → Fin n)
    (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (q : ℕ) : Prop :=
  2 ≤ d ∧
  (∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z))) ∧
  (∀ z, ‖s z‖ = 1) ∧
  (∀ j a, Full (fun z : {z // A j z = a} => s z.val)) ∧
  ∀ x y, (∀ j, A j y ≠ A j x) → ‖inner ℂ (s x) (s y)‖ = 1 / (q : ℝ)

theorem flat_data_check (A : Table d n) (s : Square n) (pos : 0 < q) :
    Flat A s q ↔ FlatData A s q := by
  have nz : (q : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    exact ⟨h.two,h.oa,h.comp.unit,fun j a => (basis_iff _).mp (h.comp.basis (j,a)),
      fun x y hy => (eq_div_iff nz).mpr ((mul_comm _ _).trans (h.value (mem_far.mpr hy)))⟩
  · rintro ⟨two,oa,unit,bases,vals⟩
    exact ⟨oa,⟨unit,fun l => (basis_iff _).mpr (bases l.1 l.2)⟩,two,
      fun {x y} hy => (mul_comm _ _).trans ((eq_div_iff nz).mp (vals x y (mem_far.mp hy)))⟩

def Extremal (A : Fin (t+1) → Fin n × Fin n → Fin n)
    (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (q : ℕ) : Prop :=
  2 ≤ q ∧ n = t+q^2 ∧ t = q*(q^2-2) ∧ FlatData A s q

theorem extremal_check (A : Table (t+1) n) (s : Square n) (q : ℕ) :
    Tight A s q ↔ Extremal A s q := by
  constructor
  · intro h
    have e := h.parameter
    refine ⟨h.large,h.size,?_,(flat_data_check A s h.pos).mp h.toFlat⟩
    rw [Nat.mul_sub,show q*q^2 = q^3 by ring,Nat.mul_comm q 2]
    omega
  · rintro ⟨large,size,eq,flat⟩
    refine ⟨(flat_data_check A s (by omega)).mpr flat,large,size,?_⟩
    rw [eq,Nat.mul_sub,show q*q^2 = q^3 by ring,Nat.mul_comm q 2]
    have base := Nat.pow_le_pow_left large 2
    have le := Nat.mul_le_mul_left q base
    rw [show q*q^2 = q^3 by ring] at le
    omega

/-- All conclusions at equality, checked without importing the contradiction. -/
theorem equality_structure_check
    (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : Conditions v)
    (i : Fin t) (r u : Fin n)
    (diff : Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (u,c)}))
    (eq : t^2 = (n-t)*(n-t-2)^2) :
    Function.Injective (fun z => Submodule.span ℂ {v i z}) ∧
    (∀ j, j ≠ i → ∀ a b, Set.range (fun c => Submodule.span ℂ {v j (a,c)}) =
      Set.range (fun c => Submodule.span ℂ {v j (b,c)})) ∧
    ∃ (q : ℕ) (A : Fin (t+1) → Fin n × Fin n → Fin n), Extremal A (v i) q := by
  have f := (family_iff v).mpr h
  have nc : IsNonclassical (v i) := ⟨r,u,diff⟩
  obtain ⟨q,A,e⟩ := tight_of_equality f nc eq
  refine ⟨?_,fun j ne => (classical_iff_rows (f.square j)).mp (Strict.companions f nc eq j ne),
    q,A,(extremal_check A _ q).mp e⟩
  intro x y he
  exact by_contra (fun ne => Strict.single_diff (Strict.all_single f nc eq x) ne he)

end Nonclassical.Checks

#print axioms Nonclassical.common
#print axioms Nonclassical.mem_common
#print axioms Nonclassical.Strict.mixed
#print axioms Nonclassical.Strict.mixed_nonneg
#print axioms Nonclassical.Strict.mixed_sum
#print axioms Nonclassical.Strict.other_sum
#print axioms Nonclassical.Strict.chosen
#print axioms Nonclassical.Strict.budget
#print axioms Nonclassical.Strict.point
#print axioms Nonclassical.IsFamily.common_bound
#print axioms Nonclassical.IsFamily.shared_bound

#print axioms Nonclassical.Strict.needed_occ
#print axioms Nonclassical.Strict.few
#print axioms Nonclassical.Strict.row_width
#print axioms Nonclassical.Strict.one_or_full
#print axioms Nonclassical.Strict.single
#print axioms Nonclassical.Strict.single_diff
#print axioms Nonclassical.Strict.onRow
#print axioms Nonclassical.Strict.mem_onRow
#print axioms Nonclassical.Strict.row_sum
#print axioms Nonclassical.Strict.row_pos
#print axioms Nonclassical.Strict.count_rows
#print axioms Nonclassical.Strict.norm_cross
#print axioms Nonclassical.Strict.row_many

#print axioms Nonclassical.Strict.maximum
#print axioms Nonclassical.Strict.lower_count
#print axioms Nonclassical.Strict.sqrt_interval
#print axioms Nonclassical.Strict.round_second
#print axioms Nonclassical.Strict.enough
#print axioms Nonclassical.rounding_nat
#print axioms Nonclassical.rounding
#print axioms Nonclassical.Strict.second_strict
#print axioms Nonclassical.Strict.equality_parameters

#print axioms Nonclassical.Incidence.far_symm
#print axioms Nonclassical.Incidence.far_ne
#print axioms Nonclassical.Incidence.far_or_collinear
#print axioms Nonclassical.Incidence.through_not_far
#print axioms Nonclassical.Incidence.B_symm
#print axioms Nonclassical.Incidence.sum_parallel
#print axioms Nonclassical.Incidence.count_parallel
#print axioms Nonclassical.Incidence.IsOA.adj_count
#print axioms Nonclassical.Incidence.IsOA.adj_size
#print axioms Nonclassical.Incidence.Completion.hit_far
#print axioms Nonclassical.Incidence.Completion.full_sum
#print axioms Nonclassical.Incidence.Completion.adj_sum
#print axioms Nonclassical.Incidence.Flat
#print axioms Nonclassical.Incidence.Flat.hit
#print axioms Nonclassical.Incidence.Flat.mass_val
#print axioms Nonclassical.Incidence.Flat.both
#print axioms Nonclassical.Incidence.Flat.components_eq
#print axioms Nonclassical.Incidence.Flat.norm_cross

#print axioms Nonclassical.Strict.all_single
#print axioms Nonclassical.Strict.companions
#print axioms Nonclassical.Strict.sum_far
#print axioms Nonclassical.Strict.of_cap
#print axioms Nonclassical.Incidence.Tight
#print axioms Nonclassical.Incidence.Tight.tpos
#print axioms Nonclassical.Incidence.Tight.pos
#print axioms Nonclassical.Incidence.Tight.gap
#print axioms Nonclassical.Incidence.Tight.real_n
#print axioms Nonclassical.Incidence.Tight.real_t
#print axioms Nonclassical.Incidence.Tight.complex_n
#print axioms Nonclassical.Incidence.Tight.complex_t
#print axioms Nonclassical.Incidence.Tight.far_size
#print axioms Nonclassical.Incidence.Tight.adjacent_size
#print axioms Nonclassical.Incidence.Tight.orthogonal_size
#print axioms Nonclassical.tight_of_equality

#print axioms Nonclassical.Checks.FlatData
#print axioms Nonclassical.Checks.flat_data_check
#print axioms Nonclassical.Checks.Extremal
#print axioms Nonclassical.Checks.extremal_check
#print axioms Nonclassical.Checks.equality_structure_check
