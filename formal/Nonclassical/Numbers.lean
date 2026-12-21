module

public import Nonclassical.Moments

/-! # The multiplicity inequalities at orders seven, eight, and nine -/

@[expose] public section
noncomputable section

namespace Nonclassical

/-- At order seven the first bound leaves the possibility m = 2.
Inclusion-exclusion then gives 15 ≤ |R| ≤ 11. -/
theorem multiplicity_seven {v : Family 3 7} (h : IsFamily v) (i : Fin 3) (x : Cell 7) :
    mult (v i) x = 1 ∨ mult (v i) x = 7 := by
  have pos := mult_pos (v i) x
  have le := (h.square i).mult_le x
  by_cases full : mult (v i) x = 7
  · exact Or.inr full
  have w := h.row_three (by decide) i
  have p := h.partial_bound i x w (lt_of_le_of_ne le full)
  norm_num [denominator] at p
  have two : mult (v i) x ≤ 2 := by
    exact_mod_cast (show (mult (v i) x : ℝ) ≤ 2 by linarith only [p])
  by_cases m : mult (v i) x = 2
  · have a := h.free_lower i x w
    have b := h.free_upper₂ i x
    rw [m] at a b
    norm_num at a b
    omega
  · omega

theorem multiplicity_eight {v : Family 4 8} (h : IsFamily v) (i : Fin 4) (x : Cell 8) :
    mult (v i) x = 1 ∨ mult (v i) x = 8 := by
  have pos := mult_pos (v i) x
  have le := (h.square i).mult_le x
  by_cases full : mult (v i) x = 8
  · exact Or.inr full
  have p := h.partial_bound i x (row_four_eight h i) (lt_of_le_of_ne le full)
  norm_num [denominator] at p
  have one : mult (v i) x ≤ 1 := by
    exact_mod_cast (show (mult (v i) x : ℝ) ≤ 1 by linarith only [p])
  exact Or.inl (le_antisymm one pos)

namespace Nine
variable {v : Family 4 9} (h : IsFamily v) (i : Fin 4) (x : Cell 9)
include h

theorem alternatives :
    mult (v i) x = 1 ∨ mult (v i) x = 3 ∨ mult (v i) x = 9 := by
  have pos := mult_pos (v i) x
  have le := (h.square i).mult_le x
  by_cases full : mult (v i) x = 9
  · exact Or.inr (Or.inr full)
  have w := h.row_three (by decide) i
  have p := h.partial_bound i x w (lt_of_le_of_ne le full)
  norm_num [denominator] at p
  have three : mult (v i) x ≤ 3 := by
    exact_mod_cast (show (mult (v i) x : ℝ) ≤ 3 by linarith only [p])
  by_cases m : mult (v i) x = 2
  · have a := h.free_lower i x w
    have b := h.free_upper₂ i x
    rw [m] at a b
    norm_num at a b
    omega
  · omega

theorem equality_case (hm : mult (v i) x = 3) :
    (free v i x).card = 18 ∧
    (∀ j ∈ competitors i, ∀ z, q v i x j z = 0 ∨ q v i x j z = 1) ∧
    ∀ z ∈ active v i x, rMass v i x z = 2 := by
  have low := h.free_lower i x (h.row_three (by decide) i)
  have high := h.free_upper i x (by omega)
  have cap : capacity 9 4 (mult (v i) x) = 18 := by norm_num [hm,capacity,denominator]
  rw [hm] at low
  norm_num at low
  have he : ((free v i x).card : ℝ) = capacity 9 4 (mult (v i) x) := by
    apply le_antisymm high
    rw [cap]
    exact_mod_cast low
  obtain ⟨binary,total⟩ := h.free_upper_eq i x (by omega) he
  refine ⟨by exact_mod_cast he.trans cap,binary,?_⟩
  intro z hz
  have e := total z hz
  norm_num [hm,denominator] at e
  linarith only [e]

lemma mass_alt (j : Coord 4) (x z : Cell 9) :
    mass (coord v j) x z = 1 ∨ mass (coord v j) x z ≤ 9 / 16 := by
  have e := h.coord_angle j x z
  norm_num at e
  exact e

end Nine

end Nonclassical
