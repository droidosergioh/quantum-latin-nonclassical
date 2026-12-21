module

public import Nonclassical.RoundingRows

/-! # The forbidden three-by-three block in sec:seven -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset
variable {v : Family 3 7} {i : Fin 3} {s : Square 7} {r p : Fin 7}
  {R C : Finset (Fin 7)} {x z : Cell 7}

/-- The two bases of the putative three-space. -/
structure Block (s : Square 7) (r p : Fin 7) (R C : Finset (Fin 7)) : Prop where
  rows : R.card = 3
  cols : C.card = 3
  left : ∀ a ∈ R, support s (r,a) p = C
  right : ∀ b ∈ C, support s (p,b) r = R

lemma Block.flip (h : Block s r p R C) : Block s p r C R :=
  ⟨h.cols,h.rows,h.right,h.left⟩

lemma Block.positive (h : Block s r p R C) (hs : IsSquare s)
    (hz : 0 < (support s z r ∩ R).card) : 0 < (support s z p ∩ C).card := by
  obtain ⟨a,ha⟩ := card_pos.mp hz
  obtain ⟨za,ar⟩ := mem_inter.mp ha
  have meet := hs.meet_of_inner (mem_support.mp za) p
  rw [h.left a ar] at meet
  exact card_pos.mpr meet

lemma Block.all (h : Block s r p R C) (hs : IsSquare s)
    (one : (support s z r ∩ R).card = 1) : (support s z p ∩ C).card = 3 := by
  have sub : C ⊆ support s z p := by
    intro b hb
    apply mem_support.mpr
    intro orth
    exact hs.inter_ne_one orth r (by rw [h.right b hb,one])
  rw [inter_eq_right.mpr sub,h.cols]

lemma Block.four (h : Block s r p R C) (hs : IsSquare s) {a : Fin 7} (ha : a ∈ R)
    (hit : mass s (r,a) z ≠ 0) :
    4 ≤ (support s z r ∩ R).card + (support s z p ∩ C).card := by
  rw [mass_symm] at hit
  have u := card_pos.mpr (show (support s z r ∩ R).Nonempty from
    ⟨a,mem_inter.mpr ⟨mem_support.mpr (mass_ne.mp hit),ha⟩⟩)
  have w := h.positive hs u
  by_cases e : (support s z r ∩ R).card = 1
  · rw [e,h.all hs e]
  by_cases f : (support s z p ∩ C).card = 1
  · rw [f,h.flip.all hs f]
  omega

/-- A sharp weighted count of hits at one centre, including the centre
itself. The indicator is bounded by the unused competing mass off the centre. -/
lemma hits_bound (h : IsFamily v) (i : Fin 3) (x : Cell 7) (r b : Fin 7) :
    ∑ z, mass (v i) x z * (if b ∈ support (v i) z r then (1 : ℝ) else 0)
      ≤ 3 + 4*mass (v i) x (r,b) := by
  let y : Cell 7 := (r,b)
  have each (z) (_ : z ∈ (univ : Finset (Cell 7))) :
      mass (v i) x z * (if b ∈ support (v i) z r then (1 : ℝ) else 0) ≤
        mass (v i) x z - mass (v i) x z * otherMass v i y z +
          (if y = z then 4*mass (v i) x y else 0) := by
    by_cases ne : y = z
    · subst z
      rw [ite_eq_left rfl,h.otherMass_self]
      norm_num
      split <;> linarith only [mass_nonneg (v i) x y]
    rw [ite_eq_right ne,add_zero]
    split
    · rename_i hit
      have hy : inner ℂ (v i y) (v i z) ≠ 0 :=
        fun e => mem_support.mp hit (inner_eq_zero_symm.mp e)
      rw [h.otherMass_zero i ne hy,mul_zero,sub_zero,mul_one]
    · rw [mul_zero]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (mass_nonneg _ _ _) (h.otherMass_le i ne))
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_sub_distrib,h.sum_mass_other,(h.square i).total_mass,
    sum_ite_eq,ite_eq_left (mem_univ _)] at e
  norm_num at e ⊢
  exact e

lemma hits_row (h : IsFamily v) (i : Fin 3) (x : Cell 7) (r : Fin 7)
    (R : Finset (Fin 7)) (size : R.card = 3) :
    ∑ z, mass (v i) x z * ((support (v i) z r ∩ R).card : ℝ) ≤ 13 := by
  have each (z : Cell 7) :
      ((support (v i) z r ∩ R).card : ℝ) =
      ∑ b ∈ R, if b ∈ support (v i) z r then (1 : ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_comm]
  simp only [each,mul_sum]
  rw [sum_comm]
  have e := sum_le_sum (s := R) (fun b _ => hits_bound h i x r b)
  rw [sum_add_distrib,sum_const,size,nsmul_eq_mul,← mul_sum] at e
  have low := sum_le_sum_of_subset_of_nonneg (f := fun b => mass (v i) x (r,b))
    (subset_univ R) (fun _ _ _ => mass_nonneg _ _ _)
  rw [(h.square i).row_mass] at low
  norm_num at e ⊢
  linarith only [e,low]

theorem forbidden_block (h : IsFamily v) (i : Fin 3) (b : Block (v i) r p R C) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by rw [b.rows]; decide)
  let x : Cell 7 := (r,a)
  have each (z) (_ : z ∈ (univ : Finset (Cell 7))) :
      mass (v i) x z * 4 ≤ mass (v i) x z * ((support (v i) z r ∩ R).card : ℝ) +
        mass (v i) x z * ((support (v i) z p ∩ C).card : ℝ) := by
    by_cases hit : mass (v i) x z = 0
    · simp [hit]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ _)
    exact_mod_cast b.four (h.square i) ha hit
  have e := sum_le_sum each
  rw [sum_add_distrib,← sum_mul,(h.square i).total_mass] at e
  norm_num at e
  linarith only [e,hits_row h i x r R b.rows,hits_row h i x p C b.cols]

end Nonclassical.Seven
