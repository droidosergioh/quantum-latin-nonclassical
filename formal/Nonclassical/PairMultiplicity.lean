module

public import Nonclassical.AdjacentSpectrum

/-! # The multiplicity formula in the last display of sec:strict -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Tight
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x w : Cell n}
variable (h : Tight A s q)
include h

lemma coefficient_ne : (q : ℂ)^2-q ≠ 0 := by
  apply sub_ne_zero.mpr
  have lt : q < q^2 := by nlinarith [h.large]
  exact_mod_cast lt.ne'

theorem high_projection (adj : w ∈ far A x) :
    LinearMap.IsProj (highSpace A s x w q)
      (((q : ℂ)^2-q)⁻¹ • highPart A s x w q) := by
  constructor
  · intro u
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (h.high_mem adj u)
  · intro u hu
    obtain ⟨⟨hx,hw⟩,he⟩ := mem_highSpace.mp hu
    rw [LinearMap.smul_apply,h.high_action adj hx hw,he,
      ← sub_smul,show (q : ℂ)^2-1-(q-1) = (q : ℂ)^2-q by ring,
      inv_smul_smul₀ h.coefficient_ne]

theorem high_trace (adj : w ∈ far A x) :
    LinearMap.trace ℂ (Space n) (highPart A s x w q) =
      (n : ℂ)-2-2*((q : ℂ)^2-2) := by
  rw [highPart,map_sub,map_smul,map_sub,LinearMap.trace_one,trace_proj,
    h.adjusted_trace adj,smul_eq_mul,show Module.finrank ℂ (Space n) = n by simp [Space],
    show inner ℂ (s w) (s w) = 1 by simp [h.comp.unit],h.complex_n,h.complex_t]
  ring

/-- The factor on the left is b-q. No spectral multiplicity is assumed. -/
theorem multiplicity_identity (adj : w ∈ far A x) :
    ((q : ℂ)^2-q) * (Module.finrank ℂ (highSpace A s x w q) : ℂ) =
      q*(n-2 : ℂ) - 2*((q : ℂ)^2-2) - (q-1 : ℂ)*(n-2 : ℂ) := by
  have tr := (h.high_projection adj).trace
  rw [map_smul,smul_eq_mul,h.high_trace adj] at tr
  rw [← tr,mul_inv_cancel_left₀ h.coefficient_ne]
  ring

/-- The alleged multiplicity would have to be q-2/q. -/
theorem multiplicity (adj : w ∈ far A x) :
    q * Module.finrank ℂ (highSpace A s x w q) + 2 = q^2 := by
  have e := h.multiplicity_identity adj
  rw [h.complex_n,h.complex_t] at e
  have ne : (q : ℂ)-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show q ≠ 1 by have := h.large; omega)
  have f : (q : ℂ) * (Module.finrank ℂ (highSpace A s x w q) : ℂ) + 2 = (q : ℂ)^2 := by
    apply mul_left_cancel₀ ne
    linear_combination e
  exact_mod_cast f

/-- A second divisibility proof using the actual eigenspace. -/
theorem divides_via_eigenspace (adj : w ∈ far A x) : q ∣ 2 := by
  have e := h.multiplicity adj
  exact (Nat.dvd_add_right (dvd_mul_right q _)).mp (e.symm ▸ dvd_pow_self q (by decide : 2 ≠ 0))

end Nonclassical.Incidence.Tight
