module

public import Nonclassical.SevenDesign
public import Nonclassical.TightArray

/-! # The chain of opposite corners forces constant moduli -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Incidence
variable {s : Square 7} {r p i j a b : Fin 7} {v : Family 3 7}

namespace WeightFour
variable (h : WeightFour s) (hs : IsSquare s)
include h hs

/-- Compare any two entries of a row through four opposite corners. -/
theorem equal (rp : r ≠ p) (ia : a ∈ support s (r,i) p) (ib : b ∈ support s (r,i) p) :
    overlap s (r,i) (p,a) = overlap s (r,i) (p,b) := by
  exact design_equal (fun j => support s (r,j) p) (fun j c => overlap s (r,j) (p,c))
    (fun _ => h _ _ _ rp) (h.two hs rp) (h.pair_row hs rp) (h.opposite hs rp) ia ib

theorem modulus (rp : r ≠ p) (ia : a ∈ support s (r,i) p) :
    2 * overlap s (r,i) (p,a) = 1 := by
  have e := hs.support_mass (r,i) p
  have each (c) (hc : c ∈ support s (r,i) p) : mass s (r,i) (p,c) =
      overlap s (r,i) (p,a)^2 := by rw [mass,h.equal hs rp hc ia]
  rw [sum_congr rfl each,sum_const,h _ _ _ rp,nsmul_eq_mul] at e
  norm_num at e
  apply (sq_eq_sq₀ (mul_nonneg (by norm_num) (overlap_nonneg _ _ _)) zero_le_one).mp
  linarith only [e]

lemma cap {x y : Cell 7} (ne : x ≠ y) : (2 : ℝ) * overlap s x y ≤ 1 := by
  by_cases hit : inner ℂ (s x) (s y) = 0
  · simp [overlap,hit]
  have rp : x.1 ≠ y.1 := fun e => hit (hs.along_row ne e)
  exact (h.modulus hs rp (mem_support.mpr hit)).le

end WeightFour

/-- The nonclassical output would give a completion using every
noncollinear pair, each with modulus one half. -/
theorem flat_of_nonclassical (h : IsFamily v) {j : Fin 3} (nc : IsNonclassical (v j)) :
    ∃ A : Table 4 7, Flat A (v j) 2 := by
  have others := others_classical (by decide) h nc
  obtain ⟨A,oa,c⟩ := h.array_of_others others
  refine ⟨A,Strict.of_cap (h.square j) c oa (by decide) (by decide) ?_⟩
  intro x y adj
  simpa only [Nat.cast_ofNat] using
    (weight_four h nc).cap (h.square j) (far_ne (by decide) adj)

end Nonclassical.Seven
