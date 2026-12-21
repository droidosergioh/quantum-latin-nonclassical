import Nonclassical.SevenUnitary

/-! The two unitary-matrix results without any array or square assumptions. -/

namespace Nonclassical.Checks
open Finset Seven Transition
open scoped Matrix
variable {k : ℕ}

def UnitaryData (M : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  M * Mᴴ = 1 ∧
  (∀ i, 3 ≤ {a | M i a ≠ 0}.ncard ∧ {a | M i a ≠ 0}.ncard ≤ 4) ∧
  (∀ a, 3 ≤ {i | M i a ≠ 0}.ncard ∧ {i | M i a ≠ 0}.ncard ≤ 4) ∧
  ¬ ∃ I J : Finset (Fin k), I.card = 3 ∧ J.card = 3 ∧
    (∀ i ∈ I, ∀ j, M i j ≠ 0 ↔ j ∈ J) ∧ (∀ j ∈ J, ∀ i, M i j ≠ 0 ↔ i ∈ I)

lemma row_length (M : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) :
    {a | M i a ≠ 0}.ncard = (row M i).card := by
  have eq : {a | M i a ≠ 0} = (↑(row M i) : Set (Fin k)) := by ext a; exact mem_row.symm
  rw [eq,Set.ncard_coe_finset]

lemma column_length (M : Matrix (Fin k) (Fin k) ℂ) (a : Fin k) :
    {i | M i a ≠ 0}.ncard = (col M a).card := by
  have eq : {i | M i a ≠ 0} = (↑(col M a) : Set (Fin k)) := by ext i; exact mem_col.symm
  rw [eq,Set.ncard_coe_finset]

theorem window_check (M : Matrix (Fin k) (Fin k) ℂ) :
    UnitaryData M ↔ Window M univ univ := by
  simp only [UnitaryData,row_length,column_length]
  constructor
  · rintro ⟨unit,rows,cols,no⟩
    refine whole_window (Matrix.mem_unitaryGroup_iff.mpr unit) rows cols ?_
    intro I J si sj left right
    apply no
    exact ⟨I,J,si,sj,fun i hi j => by rw [← mem_row,left i hi],
      fun j hj i => by rw [← mem_col,right j hj]⟩
  · intro h
    refine ⟨Matrix.mem_unitaryGroup_iff.mp h.unitary,
      fun i => ⟨h.lr i (mem_univ _),h.ur i (mem_univ _)⟩,
      fun j => ⟨h.lc j (mem_univ _),h.uc j (mem_univ _)⟩,?_⟩
    rintro ⟨I,J,si,sj,left,right⟩
    exact h.block I J si sj (fun i hi => Finset.ext fun j => mem_row.trans (left i hi j))
      (fun j hj => Finset.ext fun i => mem_col.trans (right j hj i))

theorem matrix_six_check (M : Matrix (Fin 6) (Fin 6) ℂ) (h : UnitaryData M) :
    {i | {a | M i a ≠ 0}.ncard = 3}.ncard ≤ 2 ∧
    {a | {i | M i a ≠ 0}.ncard = 3}.ncard ≤ 2 := by
  have rows : {i | {a | M i a ≠ 0}.ncard = 3} = (↑(triples M univ) : Set (Fin 6)) := by
    ext i
    simp [triples,row_length]
  have cols : {a | {i | M i a ≠ 0}.ncard = 3} = (↑(triples Mᴴ univ) : Set (Fin 6)) := by
    ext a
    simp [triples,column_length,star_row]
  rw [rows,cols,Set.ncard_coe_finset,Set.ncard_coe_finset]
  have w := (window_check M).mp h
  exact ⟨(matrix_six w).1,(matrix_six w.star).1⟩

theorem matrix_seven_check (M : Matrix (Fin 7) (Fin 7) ℂ) (h : UnitaryData M) :
    (∀ i, {a | M i a ≠ 0}.ncard = 4) ∧ (∀ a, {i | M i a ≠ 0}.ncard = 4) ∧
      ∀ i a, M i a ≠ 0 → ‖M i a‖ = 1/2 := by
  simp only [row_length,column_length]
  exact matrix_seven ((window_check M).mp h)

end Nonclassical.Checks

#print axioms Nonclassical.Seven.Block
#print axioms Nonclassical.Seven.Block.flip
#print axioms Nonclassical.Seven.Block.positive
#print axioms Nonclassical.Seven.Block.all
#print axioms Nonclassical.Seven.Block.four
#print axioms Nonclassical.Seven.hits_bound
#print axioms Nonclassical.Seven.hits_row
#print axioms Nonclassical.Seven.forbidden_block

#print axioms Nonclassical.Seven.Window
#print axioms Nonclassical.Seven.at_least_two
#print axioms Nonclassical.Seven.third
#print axioms Nonclassical.Seven.elimination
#print axioms Nonclassical.Seven.Window.repeated_sub
#print axioms Nonclassical.Seven.Window.repeated_eq
#print axioms Nonclassical.Seven.Window.distinct

#print axioms Nonclassical.Seven.triples
#print axioms Nonclassical.Seven.Large
#print axioms Nonclassical.Seven.Window.component_sub
#print axioms Nonclassical.Seven.Window.touched
#print axioms Nonclassical.Seven.Window.avoid
#print axioms Nonclassical.Seven.Window.inside
#print axioms Nonclassical.Seven.Window.not_one_outside
#print axioms Nonclassical.Seven.Window.mixed
#print axioms Nonclassical.Seven.Window.triple_count

#print axioms Nonclassical.Seven.pair_exhausts
#print axioms Nonclassical.Seven.Window.another
#print axioms Nonclassical.Seven.Window.realize_pair
#print axioms Nonclassical.Seven.Window.contains
#print axioms Nonclassical.Seven.Window.outer_unique
#print axioms Nonclassical.Seven.Window.no_triple

#print axioms Nonclassical.Seven.kept
#print axioms Nonclassical.Seven.kept_card
#print axioms Nonclassical.Seven.kept_iff
#print axioms Nonclassical.Seven.kept_sub
#print axioms Nonclassical.Seven.kept_single
#print axioms Nonclassical.Seven.kept_min
#print axioms Nonclassical.Seven.kept_max
#print axioms Nonclassical.Seven.window
#print axioms Nonclassical.Seven.needed_bound
#print axioms Nonclassical.Seven.two_full_tight
#print axioms Nonclassical.Seven.not_two
#print axioms Nonclassical.Seven.six_lower
#print axioms Nonclassical.Seven.not_one
#print axioms Nonclassical.Seven.no_full
#print axioms Nonclassical.Seven.WeightFour
#print axioms Nonclassical.Seven.weight_four

#print axioms Nonclassical.Seven.support_symm
#print axioms Nonclassical.Seven.row_intersections
#print axioms Nonclassical.Seven.opposite_aux
#print axioms Nonclassical.Seven.lengths
#print axioms Nonclassical.Seven.WeightFour.two
#print axioms Nonclassical.Seven.WeightFour.rectangle
#print axioms Nonclassical.Seven.WeightFour.opposite
#print axioms Nonclassical.Seven.WeightFour.pair_row

#print axioms Nonclassical.Seven.outside_letter
#print axioms Nonclassical.Seven.design_equal

#print axioms Nonclassical.Seven.star_unitary
#print axioms Nonclassical.Seven.star_row
#print axioms Nonclassical.Seven.star_col
#print axioms Nonclassical.Seven.whole_window
#print axioms Nonclassical.Seven.Window.star
#print axioms Nonclassical.Seven.matrix_six
#print axioms Nonclassical.Seven.matrix_four
#print axioms Nonclassical.Seven.matrix_four_col
#print axioms Nonclassical.Seven.matrix_two
#print axioms Nonclassical.Seven.matrix_pair
#print axioms Nonclassical.Seven.matrix_rectangle
#print axioms Nonclassical.Seven.matrix_opposite
#print axioms Nonclassical.Seven.matrix_modulus
#print axioms Nonclassical.Seven.matrix_seven

#print axioms Nonclassical.Checks.UnitaryData
#print axioms Nonclassical.Checks.row_length
#print axioms Nonclassical.Checks.column_length
#print axioms Nonclassical.Checks.window_check
#print axioms Nonclassical.Checks.matrix_six_check
#print axioms Nonclassical.Checks.matrix_seven_check
