import Nonclassical.StrictNumeric
import Nonclassical.Checks

/-!
Independent family statements of eq:common and t:strict with explicit
point counts, literal floor, and no separate positivity hypothesis on t.
-/

namespace Nonclassical.Checks
open Finset
variable {n t : ℕ} (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n))

theorem common_check (h : Conditions v) (gap : t+2 ≤ n) (i : Fin t)
    (x y : Fin n × Fin n) (ne : x ≠ y) (hit : inner ℂ (v i x) (v i y) ≠ 0) :
    let a (u z : Fin n × Fin n) :=
      (if u.1 = z.1 then (1 : ℝ) else 0) + (if u.2 = z.2 then 1 else 0) +
      ∑ j ∈ univ.erase i, ‖inner ℂ (v j u) (v j z)‖^2
    {z | x ≠ z ∧ y ≠ z ∧ a x z = 0 ∧ a y z = 0}.ncard ≤
      (n-2)+(n-t-1)*(n-t-2) := by
  intro a
  have eq : {z | x ≠ z ∧ y ≠ z ∧ a x z = 0 ∧ a y z = 0} =
      (↑(common v i x y) : Set (Cell n)) := by
    ext z
    exact mem_common.symm
  rw [eq,Set.ncard_coe_finset]
  exact ((family_iff v).mpr h).common_bound gap ne hit

theorem shared_check (h : Conditions v) (gap : t+2 ≤ n) (i : Fin t)
    (x y : Fin n × Fin n) (ne : x ≠ y) (hit : inner ℂ (v i x) (v i y) ≠ 0) :
    {z | inner ℂ (v i x) (v i z) ≠ 0 ∧ inner ℂ (v i z) (v i y) ≠ 0}.ncard ≤
      n+(n-t-1)*(n-t-2) := by
  have eq : {z | inner ℂ (v i x) (v i z) ≠ 0 ∧ inner ℂ (v i z) (v i y) ≠ 0} =
      (↑(shared (v i) x y) : Set (Cell n)) := by
    ext z
    rw [Set.mem_ofPred,mem_coe,mem_shared,← crossTerm_ne,crossTerm,mul_ne_zero_iff]
  rw [eq,Set.ncard_coe_finset]
  exact ((family_iff v).mpr h).shared_bound gap ne hit

theorem large_branch_check (h : Conditions v) (i : Fin t) (gap : t+2 < n)
    (lo : 2 ≤ (n-t).sqrt) (big : (n-t).sqrt*(n-t-2) < t) (x : Fin n × Fin n) :
    let m := {z | Submodule.span ℂ {v i x} = Submodule.span ℂ {v i z}}.ncard
    m = 1 ∨ m = n := by
  have eq : {z | Submodule.span ℂ {v i x} = Submodule.span ℂ {v i z}} =
      (↑(occ (v i) x) : Set (Cell n)) := by ext z; exact mem_occ.symm
  dsimp only
  rw [eq,Set.ncard_coe_finset]
  exact Strict.one_or_full ((family_iff v).mpr h) i gap lo (Strict.sqrt_interval _).2 big x

variable (h : Conditions v)
    (one : ∃ (i : Fin t) (r u : Fin n),
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (u,c)}))

include h one

theorem rounding_nat_check :
    let b := n-t
    let q := Nat.sqrt b
    t ≤ q*(b-2) ∨ q*(n-2) ≤ (b-1)*(b-2) :=
  rounding_nat ((family_iff v).mpr h) one

theorem strict_check :
    let b := n-t
    let q := ⌊Real.sqrt (b : ℝ)⌋₊
    t+2 < n ∧ (t : ℝ)/((b : ℝ)-2) ≤ max (q : ℝ) (((b : ℝ)-1)/q-1) ∧
      t^2 < b*(b-2)^2 := by
  intro b q
  unfold q
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact t_strict ((family_iff v).mpr h) one

theorem strict_ratio_check :
    2 < n-t ∧ (t : ℝ) / ((n : ℝ)-t-2) < Real.sqrt ((n : ℝ)-t) := by
  obtain ⟨gap,_,strict⟩ := strict_real ((family_iff v).mpr h) one
  rw [Nat.cast_sub (by omega : t ≤ n)] at strict
  exact ⟨gap,strict⟩

theorem integer_bound_check :
    let b := n-t
    let q := Nat.sqrt b
    t ≤ if b = q^2 then q*(b-2)-1 else max (q*(b-2)) (((b-1-q)*(b-2))/q) :=
  integer_bound ((family_iff v).mpr h) one

omit one in
theorem strict_two_check (i : Fin t) (x : Fin n × Fin n) (r c d : Fin n)
    (other : x.1 ≠ r) (diff : c ≠ d)
    (first : inner ℂ (v i x) (v i (r,c)) ≠ 0)
    (second : inner ℂ (v i x) (v i (r,d)) ≠ 0) :
    t+2 < n ∧ t^2 < (n-t)*(n-t-2)^2 :=
  strict_of_two_projections ((family_iff v).mpr h) ⟨i,x,r,other,c,d,diff,first,second⟩

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.same_terms
#print axioms Nonclassical.Incidence.Flat.scale_norm
#print axioms Nonclassical.Incidence.Flat.on_line
#print axioms Nonclassical.Incidence.Flat.terms_min
#print axioms Nonclassical.Incidence.Flat.phase_on_line
#print axioms Nonclassical.Incidence.Flat.mass_product
#print axioms Nonclassical.Incidence.Flat.ortho
#print axioms Nonclassical.Incidence.Tight.triangle
#print axioms Nonclassical.Incidence.Tight.terms_exact

#print axioms Nonclassical.Incidence.meet
#print axioms Nonclassical.Incidence.as_inter
#print axioms Nonclassical.Incidence.meet_sum
#print axioms Nonclassical.Incidence.meet_zero
#print axioms Nonclassical.Incidence.meet_le
#print axioms Nonclassical.Incidence.meet_union
#print axioms Nonclassical.Incidence.Flat.no_one
#print axioms Nonclassical.Incidence.Four.size
#print axioms Nonclassical.Incidence.Four.positive
#print axioms Nonclassical.Incidence.Four.transverse
#print axioms Nonclassical.Incidence.Four.different_parallels

#print axioms Nonclassical.Incidence.Four.total
#print axioms Nonclassical.Incidence.Four.parallel
#print axioms Nonclassical.Incidence.Four.rectangle

#print axioms Nonclassical.Incidence.Four.missing_two
#print axioms Nonclassical.Incidence.Four.impossible
#print axioms Nonclassical.no_equality_two
#print axioms Nonclassical.strict_eight

#print axioms Nonclassical.Incidence.Operator
#print axioms Nonclassical.Incidence.proj
#print axioms Nonclassical.Incidence.frame
#print axioms Nonclassical.Incidence.proj_apply
#print axioms Nonclassical.Incidence.frame_apply
#print axioms Nonclassical.Incidence.eval_frame
#print axioms Nonclassical.Incidence.trace_proj
#print axioms Nonclassical.Incidence.trace_apply_proj
#print axioms Nonclassical.Incidence.trace_frame
#print axioms Nonclassical.Incidence.trace_apply_frame
#print axioms Nonclassical.Incidence.proj_sym
#print axioms Nonclassical.Incidence.frame_sym
#print axioms Nonclassical.Incidence.eq_zero_of_square
#print axioms Nonclassical.Incidence.eq_of_moments
#print axioms Nonclassical.Incidence.trace_multiple
#print axioms Nonclassical.Incidence.Completion.frame_line
#print axioms Nonclassical.Incidence.Completion.frame_all

#print axioms Nonclassical.Incidence.frame_erase
#print axioms Nonclassical.Incidence.Completion.neighbours
#print axioms Nonclassical.Incidence.Tight.adjacent
#print axioms Nonclassical.Incidence.Tight.eval_adjacent
#print axioms Nonclassical.Incidence.Tight.phase_pair
#print axioms Nonclassical.Incidence.Tight.degree
#print axioms Nonclassical.Incidence.Tight.diagonal_frame
#print axioms Nonclassical.Incidence.Tight.diag_on_B
#print axioms Nonclassical.Incidence.Tight.diag_at_end
#print axioms Nonclassical.Incidence.Tight.trace_sq

#print axioms Nonclassical.Incidence.orthoShape
#print axioms Nonclassical.Incidence.shape_sym
#print axioms Nonclassical.Incidence.shape_swap
#print axioms Nonclassical.Incidence.shape_diag
#print axioms Nonclassical.Incidence.Tight.tr_size
#print axioms Nonclassical.Incidence.Tight.tr_shape
#print axioms Nonclassical.Incidence.Tight.tr_mixed
#print axioms Nonclassical.Incidence.Tight.ortho

#print axioms Nonclassical.Incidence.side
#print axioms Nonclassical.Incidence.mem_side
#print axioms Nonclassical.Incidence.residualVec
#print axioms Nonclassical.Incidence.side_split
#print axioms Nonclassical.Incidence.Tight.side_card
#print axioms Nonclassical.Incidence.Tight.restrict_frame
#print axioms Nonclassical.Incidence.Tight.restrict_in
#print axioms Nonclassical.Incidence.Tight.side_x
#print axioms Nonclassical.Incidence.Tight.side_col
#print axioms Nonclassical.Incidence.Tight.compare
#print axioms Nonclassical.Incidence.Tight.side_y

#print axioms Nonclassical.Incidence.adjusted
#print axioms Nonclassical.Incidence.eigen_frame
#print axioms Nonclassical.Incidence.trace_divides
#print axioms Nonclassical.Incidence.Tight.adjusted_eigen
#print axioms Nonclassical.Incidence.Tight.adjusted_residual
#print axioms Nonclassical.Incidence.Tight.adjusted_square
#print axioms Nonclassical.Incidence.Tight.residual_length
#print axioms Nonclassical.Incidence.Tight.adjusted_trace
#print axioms Nonclassical.Incidence.Tight.divides_two
#print axioms Nonclassical.Incidence.Tight.parameter_two

#print axioms Nonclassical.no_tight
#print axioms Nonclassical.strict_upper
#print axioms Nonclassical.t_strict
#print axioms Nonclassical.t_strict_set
#print axioms Nonclassical.strict_of_two_projections
#print axioms Nonclassical.four_deficit_ge_eight

#print axioms Nonclassical.Strict.max_lt_sqrt
#print axioms Nonclassical.strict_real
#print axioms Nonclassical.roundedCap
#print axioms Nonclassical.integer_bound

#print axioms Nonclassical.Checks.common_check
#print axioms Nonclassical.Checks.shared_check
#print axioms Nonclassical.Checks.large_branch_check
#print axioms Nonclassical.Checks.rounding_nat_check
#print axioms Nonclassical.Checks.strict_check
#print axioms Nonclassical.Checks.strict_ratio_check
#print axioms Nonclassical.Checks.integer_bound_check
#print axioms Nonclassical.Checks.strict_two_check
