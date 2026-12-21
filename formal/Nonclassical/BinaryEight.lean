module

public import Nonclassical.DiagonalLabels
public import Nonclassical.AlternatingSeven

/-! # The binary matrix for the equality case at order eight -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence

namespace Incidence.Four

def binary (A : Table 5 8) (f g : Fin 7 → Cell 8) : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of (fun i j => if g j ∈ far A (f i) then 1 else 0)

variable {A : Table 5 8} {s : Square 8}
namespace Diagonal
variable {o : Cell 8} {f g : Fin 7 → Cell 8} (e : Diagonal A o f g) (h : Tight A s 2)

include e in
lemma diag (i) : binary A f g i i = 0 := by
  have no : g i ∉ far A (f i) := fun p => mem_far.mp p 2 (e.columns i).symm
  simp [binary,no]

include e h

lemma sym (i j) : binary A f g i j = binary A f g j i := by
  simp only [binary,Matrix.of_apply]
  exact if_congr (not_iff_not.mp ⟨e.swap_zero h i j,e.swap_zero h j i⟩) rfl rfl

lemma orth (i j) : ∑ k, binary A f g i k * binary A f g j k = 0 := by
  calc
    _ = ∑ k, if g k ∈ far A (f i) ∧ g k ∈ far A (f j) then (1 : ZMod 2) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      by_cases a : g k ∈ far A (f i) <;> by_cases b : g k ∈ far A (f j) <;> simp [binary,a,b]
    _ = 0 := by
      rw [sum_boole,e.sum_positions h i j]
      split <;> decide

lemma distinct : Function.Injective fun i => binary A f g i := by
  intro i j eq
  by_contra ne
  have same (k) : g k ∈ far A (f i) ↔ g k ∈ far A (f j) := by
    have test := congrFun eq k
    by_cases a : g k ∈ far A (f i) <;> by_cases b : g k ∈ far A (f j) <;>
      simp [binary,a,b] at test ⊢
  have ident : (univ.filter fun k => g k ∈ far A (f i) ∧ g k ∈ far A (f i)) =
      (univ.filter fun k => g k ∈ far A (f i) ∧ g k ∈ far A (f j)) := by
    ext k
    simp only [mem_filter,same k]
  have sizes := congrArg Finset.card ident
  rw [e.sum_positions h,e.sum_positions h,ite_eq_left rfl,ite_eq_right ne] at sizes
  contradiction

end Diagonal

theorem binary_impossible (h : Tight A s 2) : False := by
  obtain ⟨f,g,e⟩ := label_diagonal h.oa (0,0)
  exact Binary.impossible (Fintype.card_fin 7) (binary A f g) e.diag (e.sym h) (e.orth h)
    (e.distinct h)

end Incidence.Four

theorem strict_eight_binary {v : Family 4 8} (h : IsFamily v) : HasClassicalLabels v := by
  apply h.classical_labels_iff.mpr
  intro i
  apply (classical_iff (h.square i)).mpr
  intro nc
  obtain ⟨q,A,e⟩ := tight_of_equality h nc (by decide)
  have size := e.size
  have large := e.large
  have eq : q = 2 := by nlinarith
  subst q
  exact Four.binary_impossible e

end Nonclassical
