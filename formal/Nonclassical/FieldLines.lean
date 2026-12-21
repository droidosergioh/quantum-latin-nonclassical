module

public import Nonclassical.SwitchPlan
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Parallel classes over a finite field

A cell has two field coordinates. Each slope reads the second coordinate
minus the slope times the first. The same array works for both parities.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.FieldLines
open Finset
variable {K : Type} [Field K] {n d : ℕ}

def lines (e : Fin n ≃ K) (m : Fin d → K) : Table d n :=
  fun i z => e.symm (e z.2 - m i * e z.1)

theorem read (e : Fin n ≃ K) (m : Fin d → K) (i : Fin d) (z : Cell n) :
    e (lines e m i z) = e z.2 - m i * e z.1 := e.apply_symm_apply _

theorem oa (e : Fin n ≃ K) {m : Fin d → K} (hm : Function.Injective m) :
    IsOA (lines e m) := by
  intro i j ne
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro z w eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have x := congrArg e a
  have y := congrArg e b
  rw [read,read] at x y
  have h : (m i - m j) * (e z.1 - e w.1) = 0 := by linear_combination y - x
  have t := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hm.ne ne)))
  rw [t] at x
  exact Prod.ext (e.injective t) (e.injective (by linear_combination x))

theorem transversals (e : Fin n ≃ K) (m : Fin d → K) :
    Transversals (lines e m) Prod.fst := by
  rintro ⟨j,b⟩
  constructor
  · intro z w hz
    have eq := congrArg e (z.property.trans w.property.symm)
    change e (lines e m j z.val) = e (lines e m j w.val) at eq
    change z.val.1 = w.val.1 at hz
    rw [read,read,hz] at eq
    exact Subtype.ext (Prod.ext hz (e.injective (by linear_combination eq)))
  · intro i
    let y := e.symm (e b + m j * e i)
    have valid : lines e m j (i,y) = b := by
      apply e.injective
      rw [read]
      simp [y]
    exact ⟨⟨(i,y),valid⟩,rfl⟩

omit [Field K] in
theorem slope_list (S : Finset K) (size : S.card = d) :
    ∃ m : Fin d → K, Function.Injective m ∧ ∀ j, m j ∈ S := by
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)).symm
  exact ⟨fun j => (f j).val,Subtype.val_injective.comp f.injective,fun j => (f j).property⟩

end Nonclassical.Incidence.FieldLines
