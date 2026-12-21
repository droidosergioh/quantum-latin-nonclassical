module

public import Nonclassical.PairMultiplicity

/-! # Explicit orthogonal splitting for the common-neighbour operator -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Tight

variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x w : Cell n}
variable (h : Tight A s q)
include h

/-- Each vector orthogonal to the given pair is an orthogonal sum of
vectors in the two claimed eigenspaces, allowing zero summands. -/
theorem split_perpendicular (adj : w ∈ far A x) (u : Space n)
    (hx : inner ℂ (s x) u = 0) (hw : inner ℂ (s w) u = 0) :
    let H := frame s (B A x w)
    ∃ a b : Space n, u = a + b ∧ inner ℂ a b = 0 ∧
      (inner ℂ (s x) a = 0 ∧ inner ℂ (s w) a = 0) ∧ H a = ((q : ℂ)-1) • a ∧
      (inner ℂ (s x) b = 0 ∧ inner ℂ (s w) b = 0) ∧ H b = ((q : ℂ)^2-1) • b := by
  intro H
  let c := (q : ℂ)^2-q
  let b := c⁻¹ • (H u - ((q : ℂ)-1) • u)
  have high : b ∈ highSpace A s x w q :=
    Submodule.smul_mem _ _ (h.compressed_spectrum adj u hx hw)
  obtain ⟨hb,eb⟩ := mem_highSpace.mp high
  change H b = _ at eb
  have eb' : c • b = H u - ((q : ℂ)-1) • u := smul_inv_smul₀ h.coefficient_ne _
  have ea : H (u-b) = ((q : ℂ)-1) • (u-b) := by
    rw [map_sub,eb,eq_add_of_sub_eq eb'.symm]
    unfold c
    module
  have orth : inner ℂ (u-b) b = 0 := by
    have e : inner ℂ (H (u-b)) b = inner ℂ (u-b) (H b) := frame_sym _ _ _ _
    rw [ea,eb,inner_smul_left] at e
    conv_rhs at e => rw [inner_smul_right]
    simp only [map_sub,map_natCast,map_one] at e
    apply (mul_eq_zero.mp (show c * inner ℂ (u-b) b = 0 from ?_)).resolve_left h.coefficient_ne
    unfold c
    linear_combination -e
  exact ⟨u-b,b,(sub_add_cancel _ _).symm,orth,
    by simp only [inner_sub_right,hx,hw,hb.1,hb.2,sub_zero,and_self],ea,hb,eb⟩

theorem real_multiplicity (adj : w ∈ far A x) :
    (Module.finrank ℂ (highSpace A s x w q) : ℝ) = (q : ℝ) - 2 / q := by
  have e : (q : ℝ) * (Module.finrank ℂ (highSpace A s x w q) : ℝ) + 2 = (q : ℝ)^2 := by
    exact_mod_cast h.multiplicity adj
  have nz : (q : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  apply mul_left_cancel₀ nz
  rw [mul_sub,mul_div_cancel₀ _ nz]
  linarith only [e]

theorem two_via_eigenspace : q = 2 := by
  have gap := h.gap
  let a : Fin n := ⟨0,by omega⟩
  have pos : 0 < (far A (a,a)).card := by
    rw [h.far_size]
    exact Nat.mul_pos (by omega) (pow_pos h.pos _)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  exact le_antisymm (Nat.le_of_dvd (by decide) (h.divides_via_eigenspace hw)) h.large

end Nonclassical.Incidence.Tight
