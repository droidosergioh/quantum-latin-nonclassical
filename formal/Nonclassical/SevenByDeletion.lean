module

public import Nonclassical.SevenDeletion
public import Nonclassical.SevenUnitary
public import Nonclassical.SevenLines
public import Nonclassical.TightArray

/-! # The direct deletion and unitary-matrix route to order seven -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence
variable {v : Family 3 7} {i : Fin 3}

namespace Seven

lemma all_retained (h : IsFamily v) (nc : IsNonclassical (v i)) (r : Fin 7) :
    kept (v i) r = univ := by
  have two := not_two h i
  have one := no_one_by_deletion h nc
  have bound := full_seven h i nc
  apply eq_univ_of_card
  rw [kept_card (h.square i),Fintype.card_fin]
  omega

theorem uniform_by_deletion (h : IsFamily v) (nc : IsNonclassical (v i))
    {x y : Cell 7} (ne : x ≠ y) (hit : inner ℂ (v i x) (v i y) ≠ 0) :
    ‖inner ℂ (v i x) (v i y)‖ = 1/2 := by
  have rows : x.1 ≠ y.1 := fun e => hit ((h.square i).along_row ne e)
  have w := window h i rows
  rw [all_retained h nc,all_retained h nc] at w
  exact (matrix_seven w).2.2 x.2 y.2 hit

theorem impossible_by_deletion (h : IsFamily v) (nc : IsNonclassical (v i)) : False := by
  obtain ⟨A,oa,c⟩ := h.array_of_others (others_classical (by decide) h nc)
  apply no_flat (A := A) (s := v i)
  apply Strict.of_cap (h.square i) c oa (by decide) (by decide)
  intro x y adj
  unfold overlap
  by_cases hit : inner ℂ (v i x) (v i y) = 0
  · simp [hit]
  rw [uniform_by_deletion h nc (far_ne (by decide) adj) hit]
  norm_num

end Seven

theorem analytic_seven_deletion (h : IsFamily v) : HasClassicalLabels v :=
  h.classical_labels_iff.mpr (fun i => (classical_iff (h.square i)).mpr
    (Seven.impossible_by_deletion h))

end Nonclassical
