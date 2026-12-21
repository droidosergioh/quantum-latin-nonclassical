module

public import Nonclassical.TriangleRule
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic.Module

/-! # Finite frame operators and the trace test for equality -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {x y : Cell n}

abbrev Operator (n : ℕ) := Module.End ℂ (Space n)

def proj (u : Space n) : Operator n := (innerₛₗ ℂ u).smulRight u

def frame (s : Square n) (S : Finset (Cell n)) : Operator n := ∑ z ∈ S, proj (s z)

lemma proj_apply (u w : Space n) : proj u w = inner ℂ u w • u := rfl

lemma frame_apply (s : Square n) (S : Finset (Cell n)) (u : Space n) :
    frame s S u = ∑ z ∈ S, inner ℂ (s z) u • s z := by
  rw [frame,LinearMap.sum_apply]
  rfl

lemma eval_frame (s : Square n) (S : Finset (Cell n)) (x y : Cell n) :
    inner ℂ (s x) (frame s S (s y)) = ∑ z ∈ S, crossTerm s x y z := by
  rw [frame_apply,inner_sum]
  exact sum_congr rfl fun z _ => by rw [inner_smul_right,mul_comm,crossTerm]

lemma trace_proj (u : Space n) : LinearMap.trace ℂ (Space n) (proj u) = inner ℂ u u :=
  LinearMap.trace_smulRight _ _

lemma trace_apply_proj (T : Operator n) (u : Space n) :
    LinearMap.trace ℂ (Space n) (T * proj u) = inner ℂ u (T u) := by
  have eq : T * proj u = (innerₛₗ ℂ u).smulRight (T u) := by
    ext1 x
    rw [mul_apply_eq_comp,proj_apply,map_smul]
    rfl
  rw [eq,LinearMap.trace_smulRight,innerₛₗ_apply_apply]

lemma trace_frame (h : ∀ z, ‖s z‖ = 1) (S : Finset (Cell n)) :
    LinearMap.trace ℂ (Space n) (frame s S) = S.card := by
  simp [frame,map_sum,trace_proj,inner_self_eq_norm_sq_to_K,h]

lemma trace_apply_frame (T : Operator n) (s : Square n) (S : Finset (Cell n)) :
    LinearMap.trace ℂ (Space n) (T * frame s S) = ∑ z ∈ S, inner ℂ (s z) (T (s z)) := by
  simp only [frame,mul_sum,map_sum,trace_apply_proj]

lemma proj_sym (u : Space n) : (proj u).IsSymmetric := by
  intro x y
  rw [proj_apply,proj_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

lemma frame_sym (s : Square n) (S : Finset (Cell n)) : (frame s S).IsSymmetric := by
  intro x y
  rw [frame,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun z _ => proj_sym (s z) x y

lemma eq_zero_of_square {T : Operator n} (sym : T.IsSymmetric)
    (zero : LinearMap.trace ℂ (Space n) (T * T) = 0) : T = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b] at zero
  have e : ∑ i, ‖T (b i)‖^2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← zero,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_apply_eq_comp,← sym,inner_self_eq_norm_sq_to_K]
    simp
  have each (i) : T (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp e i (mem_univ i)))
  ext1 u
  rw [← b.sum_repr' u]
  simp [map_sum,each]

/-- Equality in the squared trace estimate is proved by testing the
square of the difference from the proposed operator. -/
theorem eq_of_moments {T U : Operator n} (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (a : LinearMap.trace ℂ (Space n) (T * T) = LinearMap.trace ℂ (Space n) (T * U))
    (b : LinearMap.trace ℂ (Space n) (T * U) = LinearMap.trace ℂ (Space n) (U * U)) :
    T = U := by
  apply sub_eq_zero.mp
  apply eq_zero_of_square (ht.sub hu)
  rw [sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,LinearMap.trace_mul_comm ℂ U T,a,b,
    sub_self]

theorem trace_multiple {T : Operator n} {c : ℂ} (nz : c ≠ 0) (e : T * T = c • T) :
    ∃ r : ℕ, LinearMap.trace ℂ (Space n) T = c*r := by
  have idemp : IsIdempotentElem (c⁻¹ • T) := by
    unfold IsIdempotentElem
    rw [smul_mul_assoc,mul_smul_comm,e,inv_smul_smul₀ nz]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idemp).trace
  rw [map_smul,smul_eq_mul] at tr
  refine ⟨Module.finrank ℂ (LinearMap.range (c⁻¹ • T)),?_⟩
  rw [← tr,mul_inv_cancel_left₀ nz]

namespace Completion
variable (h : Completion A s)
include h

theorem frame_line (l : Line d n) : frame s (line A l) = 1 := by
  obtain ⟨b,hb⟩ := h.basis l
  ext1 u
  have e := b.sum_repr' u
  rw [hb] at e
  rw [frame_apply,sum_subtype (line A l) (fun _ => mem_line)]
  exact e

theorem frame_all (j : Fin d) : frame s univ = (n : ℂ) • (1 : Operator n) := by
  have e := sum_parallel A j (fun z => proj (s z))
  change (∑ c, frame s (line A (j,c))) = frame s univ at e
  rw [← e,sum_congr rfl (fun c _ => h.frame_line (j,c)),sum_const,card_univ,
    Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end Completion
end Nonclassical.Incidence
