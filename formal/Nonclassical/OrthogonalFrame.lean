module

public import Nonclassical.NeighbourFrame

/-! # The common-neighbour operator for an orthogonal pair -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x y : Cell n}

def orthoShape (s : Square n) (x y : Cell n) (q : ℕ) : Operator n :=
  ((q : ℂ)-1) • (1 : Operator n) + ((q : ℂ)^2-q) • (proj (s x) + proj (s y))

lemma shape_sym (s : Square n) (x y : Cell n) (q : ℕ) :
    (orthoShape s x y q).IsSymmetric := by
  apply LinearMap.IsSymmetric.add
  · exact LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.id
  · exact LinearMap.IsSymmetric.smul (by simp) ((proj_sym _).add (proj_sym _))

lemma shape_swap (s : Square n) (x y : Cell n) (q : ℕ) :
    orthoShape s x y q = orthoShape s y x q := by rw [orthoShape,orthoShape,add_comm (proj _)]

lemma shape_diag (unit : ‖s x‖ = 1) (perp : inner ℂ (s x) (s y) = 0) :
    inner ℂ (s x) (orthoShape s x y q (s x)) = (q : ℂ)^2-1 := by
  have self : inner ℂ (s x) (s x) = 1 := by simp [unit]
  simp only [orthoShape,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    proj_apply,inner_add_right,inner_smul_right,self,perp]
  ring

namespace Tight
variable (h : Tight A s q)
include h

lemma tr_size (col : Collinear A x y) :
    LinearMap.trace ℂ (Space n) (frame s (B A x y)) = ((q : ℂ)^2-1)*(q : ℂ)^2 := by
  rw [trace_frame h.comp.unit,h.orthogonal_size col,Nat.cast_mul,
    Nat.cast_sub (pow_pos h.pos _),Nat.cast_pow,Nat.cast_one]

lemma tr_shape (x y : Cell n) :
    LinearMap.trace ℂ (Space n) (orthoShape s x y q) = ((q : ℂ)^2-1)*(q : ℂ)^2 := by
  simp only [orthoShape,map_add,map_smul,LinearMap.trace_one,trace_proj,
    inner_self_eq_norm_sq_to_K,h.comp.unit,one_pow,map_one,smul_eq_mul]
  rw [show Module.finrank ℂ (Space n) = n by simp [Space],h.complex_n,h.complex_t]
  ring

lemma tr_mixed {T : Operator n}
    (tr : LinearMap.trace ℂ (Space n) T = ((q : ℂ)^2-1)*(q : ℂ)^2)
    (dx : inner ℂ (s x) (T (s x)) = (q : ℂ)^2-1)
    (dy : inner ℂ (s y) (T (s y)) = (q : ℂ)^2-1) :
    LinearMap.trace ℂ (Space n) (T * orthoShape s x y q) =
      (n : ℂ) * ((q : ℂ)^2-1) := by
  rw [orthoShape,mul_add,mul_smul_comm,mul_one,mul_smul_comm,mul_add,map_add,map_smul,
    map_smul,map_add,tr,trace_apply_proj,trace_apply_proj,dx,dy,smul_eq_mul,smul_eq_mul,
    h.complex_n,h.complex_t]
  ring

/-- Equation eq:ortho. The trace of the square of the self-adjoint
difference vanishes, hence so does the difference itself. -/
theorem ortho (col : Collinear A x y) :
    frame s (B A x y) =
      ((q : ℂ)-1) • (1 : Operator n) + ((q : ℂ)^2-q) • (proj (s x) + proj (s y)) := by
  have rev : Collinear A y x := ⟨col.1.symm,col.2.imp (fun _ he => he.symm)⟩
  have dy := h.diag_at_end rev
  rw [B_symm] at dy
  have mix := h.tr_mixed (h.tr_size col) (h.diag_at_end col) dy
  have ey := shape_diag (q := q) (h.comp.unit y) (h.comp.orthogonal rev)
  rw [shape_swap] at ey
  apply eq_of_moments (frame_sym _ _) (shape_sym s x y q)
  · exact (h.trace_sq col).trans mix.symm
  · exact mix.trans (h.tr_mixed (h.tr_shape x y)
      (shape_diag (h.comp.unit x) (h.comp.orthogonal col)) ey).symm

end Tight
end Nonclassical.Incidence
