module

public import Nonclassical.PairSpectrum
public import Nonclassical.BinaryEight

/-! # The route through eigenspace multiplicity and binary rank -/

@[expose] public section

namespace Nonclassical
open Incidence
variable {n t q : ℕ} {v : Family t n}

/-- This route imports neither the three-omission argument nor its conclusion. -/
theorem no_tight_spectral {A : Table (t+1) n} {s : Square n} (h : Tight A s q) : False := by
  obtain rfl := h.two_via_eigenspace
  have size := h.size
  have param := h.parameter
  obtain rfl : t = 4 := by omega
  obtain rfl : n = 8 := by omega
  exact Four.binary_impossible h

theorem t_strict_spectral (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    let b := n-t
    let q := b.sqrt
    t+2 < n ∧ (t : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ)-1)/q - 1) ∧
      t^2 < b*(b-2)^2 := by
  obtain ⟨i,hi⟩ := nc
  obtain ⟨gap,ineq⟩ := upper i.pos h ⟨i,hi⟩
  refine ⟨gap,rounding h ⟨i,hi⟩,lt_of_le_of_ne ineq ?_⟩
  intro eq
  obtain ⟨q,A,e⟩ := tight_of_equality h hi eq
  exact no_tight_spectral e

end Nonclassical
