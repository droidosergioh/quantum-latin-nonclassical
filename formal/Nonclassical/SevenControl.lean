import Nonclassical.SevenMatrixChecks

/-! A nonvacuity check for the local matrix statement. This one transition
matrix does not assert the existence of a family of quantum Latin squares. -/

namespace Nonclassical.Checks.Circulant
open Finset
open scoped Matrix

def entry (i j : Fin 7) : ℤ :=
  let d := (j.val + 7 - i.val) % 7
  if d = 0 then -1 else if d = 1 ∨ d = 2 ∨ d = 4 then 1 else 0

lemma integer_dot : ∀ i j, ∑ k, entry i k * entry j k = if i = j then 4 else 0 := by
  decide

lemma counts : (∀ i, (univ.filter (fun a => entry i a ≠ 0)).card = 4) ∧
    (∀ a, (univ.filter (fun i => entry i a ≠ 0)).card = 4) := by
  decide

noncomputable def U : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of (fun i j => (entry i j : ℂ) / 2)

lemma nonzero (i j : Fin 7) : U i j ≠ 0 ↔ entry i j ≠ 0 := by
  simp [U]

theorem gram : U * Uᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have dot : ∑ k, (entry i k : ℂ) * (entry j k : ℂ) = if i = j then 4 else 0 := by
    exact_mod_cast integer_dot i j
  calc
    _ = ∑ k, ((entry i k : ℂ) * entry j k)/4 := by
      refine sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_apply,U,Matrix.of_apply,star_div₀,star_ofNat,star_intCast]
      ring
    _ = _ := by rw [← sum_div,dot]; split <;> norm_num

theorem data : UnitaryData U := by
  have row (i) : {a | U i a ≠ 0}.ncard = 4 := by
    have e : {a | U i a ≠ 0} =
        (↑(univ.filter (fun a => entry i a ≠ 0)) : Set (Fin 7)) := by
      ext a
      simp only [Set.mem_ofPred,mem_coe,mem_filter,mem_univ,true_and,nonzero]
    rw [e,Set.ncard_coe_finset,counts.1]
  have col (a) : {i | U i a ≠ 0}.ncard = 4 := by
    have e : {i | U i a ≠ 0} =
        (↑(univ.filter (fun i => entry i a ≠ 0)) : Set (Fin 7)) := by
      ext i
      simp only [Set.mem_ofPred,mem_coe,mem_filter,mem_univ,true_and,nonzero]
    rw [e,Set.ncard_coe_finset,counts.2]
  refine ⟨gram,fun i => by rw [row]; decide,fun a => by rw [col]; decide,?_⟩
  rintro ⟨I,J,ci,cj,rows,_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have e : {a | U i a ≠ 0} = (↑J : Set (Fin 7)) := by ext a; exact rows i hi a
  have four := row i
  rw [e,Set.ncard_coe_finset,cj] at four
  contradiction

theorem unitary_example_check : ∃ M : Matrix (Fin 7) (Fin 7) ℂ, UnitaryData M ∧
    (∀ i j, M i j ≠ 0 → ‖M i j‖ = 1/2) :=
  ⟨U,data,(matrix_seven_check U data).2.2⟩

end Nonclassical.Checks.Circulant

#print axioms Nonclassical.Checks.Circulant.entry
#print axioms Nonclassical.Checks.Circulant.integer_dot
#print axioms Nonclassical.Checks.Circulant.counts
#print axioms Nonclassical.Checks.Circulant.U
#print axioms Nonclassical.Checks.Circulant.nonzero
#print axioms Nonclassical.Checks.Circulant.gram
#print axioms Nonclassical.Checks.Circulant.data
#print axioms Nonclassical.Checks.Circulant.unitary_example_check
