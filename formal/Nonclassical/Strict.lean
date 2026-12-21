module

public import Nonclassical.StrictEight
public import Nonclassical.TraceObstruction

/-! # The strict bound and rounding in t:strict -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Incidence
variable {n t : ℕ} {v : Family t n}

/-- Neither branch of the equality analysis uses a list of representatives. -/
theorem no_tight {q : ℕ} {A : Table (t+1) n} {s : Square n} (h : Tight A s q) : False := by
  obtain rfl := h.parameter_two
  exact no_equality_two h

theorem strict_upper (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    t+2 < n ∧ t^2 < (n-t)*(n-t-2)^2 := by
  obtain ⟨i,hi⟩ := nc
  obtain ⟨gap,ineq⟩ := upper i.pos h ⟨i,hi⟩
  refine ⟨gap,lt_of_le_of_ne ineq ?_⟩
  intro eq
  obtain ⟨q,A,e⟩ := tight_of_equality h hi eq
  exact no_tight e

/-- Both conclusions of t:strict. The nonclassical witness already implies t > 0. -/
theorem t_strict (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    let b := n-t
    let q := b.sqrt
    t+2 < n ∧ (t : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ)-1)/q - 1) ∧
      t^2 < b*(b-2)^2 :=
  ⟨(strict_upper h nc).1,rounding h nc,(strict_upper h nc).2⟩

theorem t_strict_set {S : Set (Square n)} (card : S.ncard = t)
    (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (nc : ∃ a ∈ S, IsNonclassical a) (ht : 0 < t) :
    let b := n-t
    let q := b.sqrt
    t+2 < n ∧ (t : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ)-1)/q - 1) ∧
      t^2 < b*(b-2)^2 := by
  obtain ⟨a,ha,non⟩ := nc
  obtain ⟨v,i,h,rfl⟩ := family_of_member ht card hs hp ha
  exact t_strict h ⟨i,non⟩

theorem strict_of_two_projections (h : IsFamily v) (nc : ∃ i, TwoProjections (v i)) :
    t+2 < n ∧ t^2 < (n-t)*(n-t-2)^2 := by
  obtain ⟨i,p⟩ := nc
  exact strict_upper h ⟨i,(nonclassical_iff_two (h.square i)).mpr p⟩

theorem four_deficit_ge_eight (h : IsFamily v) (hn : 8 ≤ n) (le : n-4 ≤ t) :
    HasClassicalLabels v := by
  apply h.classical_labels_iff.mpr
  intro i
  apply (classical_iff (h.square i)).mpr
  intro nc
  have large := (strict_upper h ⟨i,nc⟩).2
  have low := Nat.pow_le_pow_left (show 4 ≤ t by omega) 2
  have hi := Nat.mul_le_mul (show n-t ≤ 4 by omega)
    (Nat.pow_le_pow_left (show n-t-2 ≤ 2 by omega) 2)
  omega

end Nonclassical
