import Nonclassical.PairSpectrum
import Nonclassical.FlatChecks

/-! Independent statements of the frame identities and the spectral calculation.
This file does not import the order-eight contradiction or the strict bound. -/

namespace Nonclassical.Checks
open Finset Incidence
variable {n t q : ℕ} (A : Fin (t+1) → Fin n × Fin n → Fin n)
  (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (x y : Fin n × Fin n)

/-- Use the literal simultaneous inequalities of the orthogonal array. -/
def bothPoints : Finset (Fin n × Fin n) :=
  univ.filter (fun z => ∀ j, A j z ≠ A j x ∧ A j z ≠ A j y)

lemma bothPoints_eq : bothPoints A x y = B A x y := by
  ext z
  simp only [bothPoints,mem_filter,mem_univ,true_and,mem_B,mem_far,forall_and]

theorem high_space_check (u : EuclideanSpace ℂ (Fin n)) :
    u ∈ highSpace A s x y q ↔
      (inner ℂ (s x) u = 0 ∧ inner ℂ (s y) u = 0) ∧
        ∑ z ∈ bothPoints A x y, inner ℂ (s z) u • s z = ((q : ℂ)^2-1) • u := by
  rw [bothPoints_eq,mem_highSpace,frame_apply]

variable (h : Extremal A s q)
include h

theorem adjacency_check (ne : x ≠ y) :
    inner ℂ (s x) (s y) ≠ 0 ↔ ∀ j, A j y ≠ A j x := by
  have f := (extremal_check A s q).mpr h
  exact ⟨fun hit => mem_far.mp (f.comp.hit_far ne hit),fun a => f.toFlat.hit (mem_far.mpr a)⟩

theorem adjacent_check (u : EuclideanSpace ℂ (Fin n)) :
    (∑ z ∈ univ.filter (fun z => ∀ j, A j z ≠ A j x), inner ℂ (s z) u • s z) =
      ((q : ℂ)^2-1) • u + (t : ℂ) • (inner ℂ (s x) u • s x) := by
  have f := (extremal_check A s q).mpr h
  rw [← frame_apply]
  exact congrArg (fun T : Operator n => T u) (f.adjacent x)

theorem triangle_check (adj : ∀ j, A j y ≠ A j x) :
    (bothPoints A x y).card = q*(n-2) ∧
    ∀ z, (∀ j, A j z ≠ A j x ∧ A j z ≠ A j y) →
      (q : ℂ) * (inner ℂ (s x) (s z) * inner ℂ (s z) (s y)) = inner ℂ (s x) (s y) := by
  have f := (extremal_check A s q).mpr h
  rw [bothPoints_eq]
  exact ⟨f.adjacent_size (mem_far.mpr adj),fun z hz => f.triangle (mem_far.mpr adj)
    (mem_B.mpr ⟨mem_far.mpr (fun j => (hz j).1),mem_far.mpr (fun j => (hz j).2)⟩)⟩

theorem degree_check (ne : x ≠ y) (orth : inner ℂ (s x) (s y) = 0) :
    (bothPoints A x y).card = (q^2-1)*q^2 ∧
    ∀ z ∈ bothPoints A x y,
      (bothPoints A x y ∩ univ.filter (fun u => ∀ j, A j u ≠ A j z)).card = t := by
  have f := (extremal_check A s q).mpr h
  have col : Collinear A x y := (far_or_collinear ne).resolve_left (fun a => f.toFlat.hit a orth)
  rw [bothPoints_eq]
  exact ⟨f.orthogonal_size col,fun _ hz => f.degree col hz⟩

theorem ortho_check (ne : x ≠ y) (orth : inner ℂ (s x) (s y) = 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    (∑ z ∈ bothPoints A x y, inner ℂ (s z) u • s z) =
      ((q : ℂ)-1) • u +
        ((q : ℂ)^2-q) • (inner ℂ (s x) u • s x + inner ℂ (s y) u • s y) := by
  have f := (extremal_check A s q).mpr h
  have col : Collinear A x y := (far_or_collinear ne).resolve_left (fun a => f.toFlat.hit a orth)
  rw [bothPoints_eq,← frame_apply]
  exact congrArg (fun T : Operator n => T u) (f.ortho col)

theorem splitting_check (adj : ∀ j, A j y ≠ A j x)
    (u : EuclideanSpace ℂ (Fin n)) (hx : inner ℂ (s x) u = 0) (hy : inner ℂ (s y) u = 0) :
    let H (v : EuclideanSpace ℂ (Fin n)) := ∑ z ∈ bothPoints A x y, inner ℂ (s z) v • s z
    ∃ a b : EuclideanSpace ℂ (Fin n), u = a + b ∧ inner ℂ a b = 0 ∧
      (inner ℂ (s x) a = 0 ∧ inner ℂ (s y) a = 0) ∧ H a = ((q : ℂ)-1) • a ∧
      (inner ℂ (s x) b = 0 ∧ inner ℂ (s y) b = 0) ∧ H b = ((q : ℂ)^2-1) • b := by
  simp only [bothPoints_eq,← frame_apply]
  exact ((extremal_check A s q).mpr h).split_perpendicular (mem_far.mpr adj) u hx hy

theorem eigen_multiplicity_check (adj : ∀ j, A j y ≠ A j x) :
    let H := ∑ z ∈ bothPoints A x y, (innerₛₗ ℂ (s z)).smulRight (s z)
    let E := LinearMap.ker (innerₛₗ ℂ (s x)) ⊓ LinearMap.ker (innerₛₗ ℂ (s y))
    (Module.finrank ℂ ↥(E ⊓ Module.End.eigenspace H ((q : ℂ)^2-1)) : ℝ) =
      (q : ℝ) - 2 / q := by
  rw [bothPoints_eq]
  exact ((extremal_check A s q).mpr h).real_multiplicity (mem_far.mpr adj)

theorem parameter_check : q = 2 :=
  ((extremal_check A s q).mpr h).two_via_eigenspace

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.highSpace
#print axioms Nonclassical.Incidence.mem_highSpace
#print axioms Nonclassical.Incidence.highPart
#print axioms Nonclassical.Incidence.high_sym
#print axioms Nonclassical.Incidence.Tight.adjacent_x
#print axioms Nonclassical.Incidence.Tight.aligned
#print axioms Nonclassical.Incidence.Tight.adjusted_w
#print axioms Nonclassical.Incidence.Tight.high_w
#print axioms Nonclassical.Incidence.Tight.high_x
#print axioms Nonclassical.Incidence.Tight.compressed
#print axioms Nonclassical.Incidence.Tight.high_action
#print axioms Nonclassical.Incidence.Tight.high_mem
#print axioms Nonclassical.Incidence.Tight.compressed_spectrum

#print axioms Nonclassical.Incidence.Tight.coefficient_ne
#print axioms Nonclassical.Incidence.Tight.high_projection
#print axioms Nonclassical.Incidence.Tight.high_trace
#print axioms Nonclassical.Incidence.Tight.multiplicity_identity
#print axioms Nonclassical.Incidence.Tight.multiplicity
#print axioms Nonclassical.Incidence.Tight.divides_via_eigenspace

#print axioms Nonclassical.Incidence.Tight.split_perpendicular
#print axioms Nonclassical.Incidence.Tight.real_multiplicity
#print axioms Nonclassical.Incidence.Tight.two_via_eigenspace

#print axioms Nonclassical.Checks.bothPoints
#print axioms Nonclassical.Checks.bothPoints_eq
#print axioms Nonclassical.Checks.high_space_check
#print axioms Nonclassical.Checks.adjacency_check
#print axioms Nonclassical.Checks.adjacent_check
#print axioms Nonclassical.Checks.triangle_check
#print axioms Nonclassical.Checks.degree_check
#print axioms Nonclassical.Checks.ortho_check
#print axioms Nonclassical.Checks.splitting_check
#print axioms Nonclassical.Checks.eigen_multiplicity_check
#print axioms Nonclassical.Checks.parameter_check
