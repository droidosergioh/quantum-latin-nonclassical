module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lifting a full column rank test on an integer matrix

Lift a modular left inverse entry by entry. Multiplying by the original
matrix gives a square integer matrix whose determinant is one modulo p.
This also covers a matrix with no columns.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Over a field, a left inverse is an equivalent certificate. -/
theorem injective_iff_left_inverse {K : Type*} [Field K] [DecidableEq J]
    (M : Matrix I J K) :
    Function.Injective M.mulVec ↔ ∃ L : Matrix J I K, L * M = 1 := by
  classical
  constructor
  · intro inj
    obtain ⟨g,hg⟩ := M.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨LinearMap.toMatrix' g, Matrix.mulVecLin_injective ?_⟩
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', hg, Matrix.mulVecLin_one]
  · rintro ⟨L,hL⟩ x y h
    simpa only [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec] using congrArg L.mulVec h

/-- Only integers are cast. No vector over the target field is reduced modulo p. -/
theorem lift_injective {p : ℕ} [Fact p.Prime] (M : Matrix I J ℤ)
    (test : Function.Injective (M.map (fun a => (a : ZMod p))).mulVec)
    (K : Type*) [Field K] [CharZero K] :
    Function.Injective (M.map (fun a => (a : K))).mulVec := by
  classical
  obtain ⟨L,hL⟩ := (injective_iff_left_inverse _).mp test
  let T : Matrix J I ℤ := L.map (ZMod.cast : ZMod p → ℤ)
  have lift : T.map (Int.castRingHom (ZMod p)) = L := by
    ext j i
    exact ZMod.intCast_zmod_cast (L j i)
  have reduce : (T * M).map (Int.castRingHom (ZMod p)) = 1 := by
    rw [Matrix.map_mul,lift]
    exact hL
  have det : (T * M).det ≠ 0 := by
    intro he
    have e := (Int.castRingHom (ZMod p)).map_det (T * M)
    change _ = ((T * M).map (Int.castRingHom (ZMod p))).det at e
    rw [he,map_zero,reduce,Matrix.det_one] at e
    exact zero_ne_one e
  have nonzero : ((T * M).map (fun a => (a : K))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr det
  intro x y he
  apply Matrix.mulVec_injective_of_det_ne_zero nonzero
  change ((T * M).map (Int.castRingHom K)).mulVec x =
    ((T * M).map (Int.castRingHom K)).mulVec y
  rw [Matrix.map_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact congrArg (T.map (Int.castRingHom K)).mulVec he

theorem complex_injective_of_mod {p : ℕ} [Fact p.Prime] (M : Matrix I J ℤ)
    (test : Function.Injective (M.map (fun a => (a : ZMod p))).mulVec) :
    Function.Injective (M.map (fun a => (a : ℂ))).mulVec :=
  lift_injective M test ℂ

end Nonclassical.Incidence
