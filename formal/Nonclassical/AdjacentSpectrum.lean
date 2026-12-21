module

public import Nonclassical.TraceObstruction

/-! # The adjacent-pair eigenspaces in sec:strict

This supplementary calculation recovers the specific spectral statement
of the manuscript from the rank-one correction used by the main proof.
It does not use either exclusion theorem.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x w : Cell n}

/-- The (b-1)-eigenspace of H inside the orthogonal complement of the two cells. -/
def highSpace (A : Table (t+1) n) (s : Square n) (x w : Cell n) (q : ℕ) :
    Submodule ℂ (Space n) :=
  (LinearMap.ker (innerₛₗ ℂ (s x)) ⊓ LinearMap.ker (innerₛₗ ℂ (s w))) ⊓
    Module.End.eigenspace (frame s (B A x w)) ((q : ℂ)^2-1)

lemma mem_highSpace {u : Space n} :
    u ∈ highSpace A s x w q ↔
      (inner ℂ (s x) u = 0 ∧ inner ℂ (s w) u = 0) ∧
        frame s (B A x w) u = ((q : ℂ)^2-1) • u := by
  rw [highSpace,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,
    innerₛₗ_apply_apply,innerₛₗ_apply_apply,Module.End.mem_eigenspace_iff]

/-- On the common perpendicular space this is H-(q-1)I. -/
def highPart (A : Table (t+1) n) (s : Square n) (x w : Cell n) (q : ℕ) : Operator n :=
  ((q : ℂ)^2-q) • ((1 : Operator n) - proj (s w)) - adjusted A s x w q

lemma high_sym (A : Table (t+1) n) (s : Square n) (x w : Cell n) (q : ℕ) :
    (highPart A s x w q).IsSymmetric := by
  unfold highPart adjusted
  apply LinearMap.IsSymmetric.sub
  · exact LinearMap.IsSymmetric.smul (by simp) (LinearMap.IsSymmetric.id.sub (proj_sym _))
  · exact (frame_sym _ _).sub (LinearMap.IsSymmetric.smul (by simp) (proj_sym _))

namespace Tight
variable (h : Tight A s q)
include h

lemma adjacent_x (adj : w ∈ far A x) :
    frame s (B A x w) (s x) = ((q : ℂ)^2-2) • s x +
      ((t : ℂ)*inner ℂ (s w) (s x)) • s w := by
  rw [B_symm,B,h.restrict_in (far_symm.mp adj),h.adjacent,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,proj_apply]
  module

/-- The two vectors can have arbitrary phases. The second is aligned by
multiplication by q times its coefficient against the first. -/
lemma aligned (adj : w ∈ far A x) :
    let a := (q : ℂ)*inner ℂ (s w) (s x)
    ‖a‖ = 1 ∧ frame s (B A x w) (s x - a • s w) = 0 ∧
    frame s (B A x w) (s x + a • s w) = (2*((q : ℂ)^2-2)) • (s x + a • s w) := by
  intro a
  have act := h.adjacent_x (far_symm.mp adj)
  rw [B_symm] at act
  have first : frame s (B A x w) (s x) = ((q : ℂ)^2-2) • (s x + a • s w) := by
    rw [h.adjacent_x adj,h.complex_t]
    unfold a
    module
  have coeff : a*((t : ℂ)*inner ℂ (s x) (s w)) = (q : ℂ)^2-2 := by
    rw [h.complex_t]
    unfold a
    linear_combination ((q : ℂ)^2-2)*h.toFlat.mass_product adj
  have second : frame s (B A x w) (a • s w) = ((q : ℂ)^2-2) • (s x + a • s w) := by
    rw [map_smul,act,smul_add,smul_smul,smul_smul,coeff]
    module
  refine ⟨?_,by rw [map_sub,first,second,sub_self],?_⟩
  · unfold a
    rw [norm_mul,Complex.norm_natCast]
    exact h.value (far_symm.mp adj)
  · rw [map_add,first,second]
    module

lemma adjusted_w :
    adjusted A s x w q (s w) = 0 := by
  have ww : inner ℂ (s w) (s w) = 1 := by simp [h.comp.unit]
  have orth : inner ℂ (residualVec s x w) (s w) = 0 := by
    rw [residualVec,inner_sub_left,inner_smul_left,inner_conj_symm,ww,mul_one,sub_self]
  rw [adjusted,LinearMap.sub_apply,LinearMap.smul_apply,proj_apply,orth,zero_smul,smul_zero,
    sub_zero,frame_apply]
  apply sum_eq_zero
  intro z hz
  rw [inner_eq_zero_symm.mp (h.comp.orthogonal (side_col hz)),zero_smul]

lemma high_w : highPart A s x w q (s w) = 0 := by
  rw [highPart,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sub_apply,one_apply_eq_self,
    proj_apply,h.adjusted_w]
  simp [h.comp.unit]

lemma high_x (adj : w ∈ far A x) : highPart A s x w q (s x) = 0 := by
  have e := h.adjusted_residual adj
  rw [residualVec,map_sub,map_smul,h.adjusted_w,smul_zero,sub_zero] at e
  rw [highPart,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sub_apply,one_apply_eq_self,
    proj_apply,e,sub_self]

lemma compressed {u : Space n} (adj : w ∈ far A x)
    (hx : inner ℂ (s x) u = 0) (hw : inner ℂ (s w) u = 0) :
    adjusted A s x w q u = ((q : ℂ)^2-1) • u - frame s (B A x w) u := by
  have orth : inner ℂ (residualVec s x w) u = 0 := by
    rw [residualVec,inner_sub_left,inner_smul_left,hx,hw,mul_zero,sub_zero]
  rw [adjusted,side_split _ adj,h.adjacent]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    proj_apply,hx,hw,orth,zero_smul,smul_zero,add_zero,sub_zero]

lemma high_action {u : Space n} (adj : w ∈ far A x)
    (hx : inner ℂ (s x) u = 0) (hw : inner ℂ (s w) u = 0) :
    highPart A s x w q u = frame s (B A x w) u - ((q : ℂ)-1) • u := by
  rw [highPart,LinearMap.sub_apply,h.compressed adj hx hw,LinearMap.smul_apply,
    LinearMap.sub_apply,one_apply_eq_self,proj_apply,hw,zero_smul,sub_zero]
  module

lemma high_mem (adj : w ∈ far A x) (u : Space n) :
    highPart A s x w q u ∈ highSpace A s x w q := by
  have hx : inner ℂ (s x) (highPart A s x w q u) = 0 := by
    rw [← high_sym A s x w q,h.high_x adj,inner_zero_left]
  have hw : inner ℂ (s w) (highPart A s x w q u) = 0 := by
    rw [← high_sym A s x w q,h.high_w,inner_zero_left]
  refine mem_highSpace.mpr ⟨⟨hx,hw⟩,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← h.compressed adj hx hw,highPart,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,one_apply_eq_self,proj_apply,map_sub,map_smul,map_sub,map_smul,
    h.adjusted_w,smul_zero,sub_zero,← mul_apply_eq_comp,h.adjusted_square adj,
    LinearMap.smul_apply,sub_self]

theorem compressed_spectrum (adj : w ∈ far A x) (u : Space n)
    (hx : inner ℂ (s x) u = 0) (hw : inner ℂ (s w) u = 0) :
    frame s (B A x w) u - ((q : ℂ)-1) • u ∈ highSpace A s x w q := by
  rw [← h.high_action adj hx hw]
  exact h.high_mem adj u

end Tight
end Nonclassical.Incidence
