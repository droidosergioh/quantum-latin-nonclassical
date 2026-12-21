module

public import Nonclassical.DifferenceFrame

/-! # The trace obstruction for q larger than two -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x w : Cell n}

/-- Remove one rank-one term from the complementary frame. -/
def adjusted (A : Table (t+1) n) (s : Square n) (x w : Cell n) (q : ℕ) : Operator n :=
  frame s (side A x w) - ((q : ℂ)*((q : ℂ)^2-q)) • proj (residualVec s x w)

lemma eigen_frame {S : Finset (Cell n)} {T : Operator n} {c : ℂ}
    (each : ∀ y ∈ S, T (s y) = c • s y) (u : Space n) :
    T (frame s S u) = c • frame s S u := by
  rw [frame_apply,map_sum,smul_sum]
  exact sum_congr rfl fun y hy => by rw [map_smul,each _ hy,smul_comm]

/-- Cast back to the naturals before taking the divisibility consequence. -/
lemma trace_divides {q r : ℕ}
    (eq : (((q : ℂ)^3 - 2*q)+1)*((q : ℂ)^2-1) - ((q : ℂ)-1)*((q : ℂ)^2-1) =
      ((q : ℂ)^2-q)*r) : q ∣ 2 := by
  have nat : q*(q*r+4*q^2) + 2 = q*(r+q^4+2*q+3) := by
    have e : (q : ℂ)*(q*r+4*(q : ℂ)^2) + 2 = q*(r+(q : ℂ)^4+2*q+3) := by
      linear_combination -eq
    exact_mod_cast e
  exact (Nat.dvd_add_right (dvd_mul_right q _)).mp (nat.symm ▸ dvd_mul_right q _)

namespace Tight
variable (h : Tight A s q)
include h

lemma adjusted_eigen (adj : w ∈ far A x) {y : Cell n} (hy : y ∈ side A x w) :
    adjusted A s x w q (s y) = ((q : ℂ)^2-q) • s y := by
  have eq : inner ℂ (residualVec s x w) (s y) = inner ℂ (s x) (s y) := by
    rw [residualVec,inner_sub_left,inner_smul_left,h.comp.orthogonal (side_col hy),
      mul_zero,sub_zero]
  rw [adjusted,LinearMap.sub_apply,h.side_y adj hy,LinearMap.smul_apply,proj_apply,eq,
    smul_smul,add_sub_cancel_right]

lemma adjusted_residual (adj : w ∈ far A x) :
    adjusted A s x w q (residualVec s x w) = ((q : ℂ)^2-q) • residualVec s x w := by
  have e := eigen_frame (fun _ hy => h.adjusted_eigen adj hy) (s x)
  rw [h.side_x adj,map_smul,smul_comm ((q : ℂ)^2-q)] at e
  have ne : (t : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  exact (smul_right_injective _ ne) e

theorem adjusted_square (adj : w ∈ far A x) :
    adjusted A s x w q * adjusted A s x w q = ((q : ℂ)^2-q) • adjusted A s x w q := by
  ext1 u
  rw [mul_apply_eq_comp,LinearMap.smul_apply]
  have e := LinearMap.sub_apply (frame s (side A x w))
    (((q : ℂ)*((q : ℂ)^2-q)) • proj (residualVec s x w)) u
  change adjusted A s x w q u = _ at e
  rw [e,map_sub,eigen_frame (fun _ hy => h.adjusted_eigen adj hy),LinearMap.smul_apply,
    proj_apply,map_smul,map_smul,h.adjusted_residual adj]
  module

lemma residual_length (adj : w ∈ far A x) :
    (q : ℂ)^2 * inner ℂ (residualVec s x w) (residualVec s x w) = (q : ℂ)^2-1 := by
  have xx : inner ℂ (s x) (s x) = 1 := by simp [h.comp.unit]
  have ww : inner ℂ (s w) (s w) = 1 := by simp [h.comp.unit]
  rw [residualVec,inner_sub_left,inner_smul_left,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,xx,ww,mul_one,sub_self,mul_zero,sub_zero]
  linear_combination -(h.toFlat.mass_product adj)

theorem adjusted_trace (adj : w ∈ far A x) :
    LinearMap.trace ℂ (Space n) (adjusted A s x w q) =
      ((t : ℂ)+1)*((q : ℂ)^2-1) - ((q : ℂ)-1)*((q : ℂ)^2-1) := by
  rw [adjusted,map_sub,trace_frame h.comp.unit,h.side_card adj,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (pow_pos h.pos _),Nat.cast_pow,Nat.cast_one,map_smul,trace_proj,smul_eq_mul]
  linear_combination -((q : ℂ)-1)*(h.residual_length adj)

theorem divides_two (adj : w ∈ far A x) : q ∣ 2 := by
  have ne : (q : ℂ)^2-q ≠ 0 := by
    apply sub_ne_zero.mpr
    have lt : q < q^2 := by nlinarith [h.large]
    exact_mod_cast lt.ne'
  obtain ⟨r,e⟩ := trace_multiple ne (h.adjusted_square adj)
  rw [h.adjusted_trace adj,h.complex_t] at e
  exact trace_divides e

theorem parameter_two : q = 2 := by
  have gap := h.gap
  let a : Fin n := ⟨0,by omega⟩
  have pos : 0 < (far A (a,a)).card := by
    rw [h.far_size]
    exact Nat.mul_pos (by omega) (pow_pos h.pos _)
  obtain ⟨w,hw⟩ := card_pos.mp pos
  exact le_antisymm (Nat.le_of_dvd (by decide) (h.divides_two hw)) h.large

end Tight
end Nonclassical.Incidence
