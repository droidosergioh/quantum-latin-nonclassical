module

public import Nonclassical.ModularLift
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Comparing all ranks using integer minors

A maximal nonsingular minor is obtained by first choosing a basis of
rows, then a basis of columns on those rows. This works at rank zero.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open scoped Matrix
variable {I J : Type*} {K L : Type*} [Field K] [Field L]

/-- Every square minor, including the empty determinant, is small. -/
def SmallMinors (M : Matrix I J ℤ) (p : ℕ) : Prop :=
  ∀ r : ℕ, ∀ (rows : Fin r ↪ I) (cols : Fin r ↪ J),
    (M.submatrix rows cols).det.natAbs < p

section Rank
variable [Finite I] [Finite J]

lemma independent_rows {r : ℕ} (M : Matrix I J K) (hr : M.rank = r) :
    ∃ a : Fin r ↪ I, LinearIndependent K (M.row ∘ a) := by
  obtain ⟨κ,f,hf,span,ind⟩ := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective f hf
  let _ := Fintype.ofFinite κ
  have size := linearIndependent_iff_card_eq_finrank_span.mp ind
  rw [Set.finrank,span,Matrix.finrank_span_range_row,hr] at size
  let e := (Fintype.equivFinOfCardEq size).symm
  exact ⟨⟨f ∘ e,hf.comp e.injective⟩,ind.comp _ e.injective⟩

theorem maximal_minor (M : Matrix I J K) :
    ∃ (rows : Fin M.rank ↪ I) (cols : Fin M.rank ↪ J), (M.submatrix rows cols).det ≠ 0 := by
  obtain ⟨rows,ind⟩ := independent_rows M rfl
  let N := M.submatrix rows id
  have r : Nᵀ.rank = M.rank := by
    rw [Matrix.rank_transpose,(show LinearIndependent K N.row from ind).rank_matrix,
      Fintype.card_fin]
  obtain ⟨cols,ind'⟩ := independent_rows Nᵀ r
  have li : LinearIndependent K (M.submatrix rows cols).col := ind'
  have unit := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr li)
  exact ⟨rows,cols,((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero⟩

theorem rank_le_of_minors (M : Matrix I J K) (N : Matrix I J L)
    (preserve : ∀ r : ℕ, ∀ (a : Fin r ↪ I) (b : Fin r ↪ J),
      (M.submatrix a b).det ≠ 0 → (N.submatrix a b).det ≠ 0) : M.rank ≤ N.rank := by
  obtain ⟨a,b,det⟩ := maximal_minor M
  have le := N.rank_submatrix_le a b
  rw [Matrix.rank_of_det_ne_zero (preserve _ a b det),Fintype.card_fin] at le
  exact le

/-- Ranks of an integer matrix agree over all fields of characteristic
zero, and dominate the rank in arbitrary characteristic. -/
theorem rank_cast_le (M : Matrix I J ℤ) (K L : Type*) [Field K] [Field L] [CharZero L] :
    (M.map (fun x => (x : K))).rank ≤ (M.map (fun x => (x : L))).rank := by
  apply rank_le_of_minors
  intro r a b
  rw [Matrix.submatrix_map,Matrix.submatrix_map,← Int.cast_det,← Int.cast_det]
  intro ne
  exact Int.cast_ne_zero.mpr (fun z => ne (by rw [z,Int.cast_zero]))

theorem rank_charZero (M : Matrix I J ℤ) (K L : Type*) [Field K] [Field L]
    [CharZero K] [CharZero L] :
    (M.map (fun x => (x : K))).rank = (M.map (fun x => (x : L))).rank :=
  le_antisymm (rank_cast_le M K L) (rank_cast_le M L K)

theorem SmallMinors.rank_eq {p : ℕ} [Fact p.Prime] {M : Matrix I J ℤ} (h : SmallMinors M p)
    (K : Type*) [Field K] [CharZero K] :
    (M.map (fun x => (x : K))).rank = (M.map (fun x => (x : ZMod p))).rank := by
  apply le_antisymm _ (rank_cast_le M (ZMod p) K)
  apply rank_le_of_minors
  intro r a b
  rw [Matrix.submatrix_map,Matrix.submatrix_map,← Int.cast_det,← Int.cast_det]
  intro ne zero
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
    (by rw [Int.natAbs_natCast]; exact h r a b)
  exact ne (by rw [eq,Int.cast_zero])

end Rank

section ColumnRank
variable [Fintype J]

theorem injective_iff_rank (M : Matrix I J K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card J := by
  rw [Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Matrix.finrank_span_range_col,eq_comm]

variable [Finite I]

/-- A witness for full column rank can simply list the distinct pivot
rows, in the order of the columns. -/
theorem injective_iff_minor [DecidableEq J] (M : Matrix I J K) :
    Function.Injective M.mulVec ↔ ∃ rows : J ↪ I, (M.submatrix rows id).det ≠ 0 := by
  constructor
  · intro test
    obtain ⟨a,li⟩ := independent_rows M ((injective_iff_rank M).mp test)
    let rows := (Fintype.equivFin J).toEmbedding.trans a
    have ind : LinearIndependent K (M.submatrix rows id).row :=
      li.comp _ (Fintype.equivFin J).injective
    have inj := (injective_iff_rank _).mpr ind.rank_matrix
    exact ⟨rows,((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero⟩
  · rintro ⟨rows,det⟩ v w eq
    exact Matrix.mulVec_injective_of_det_ne_zero det
      (funext fun j => congrFun eq (rows j))

/-- The nonzero minor test expressed entirely in terms of an integer
determinant and divisibility. -/
theorem injective_mod_iff_minor [DecidableEq J] {p : ℕ} [Fact p.Prime] (M : Matrix I J ℤ) :
    Function.Injective (M.map (fun x => (x : ZMod p))).mulVec ↔
      ∃ rows : J ↪ I, ¬ (p : ℤ) ∣ (M.submatrix rows id).det := by
  rw [injective_iff_minor]
  exact exists_congr fun rows => by
    rw [Matrix.submatrix_map,← Int.cast_det,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A second proof of the characteristic-zero transfer, following the
minor argument of sec:rank directly. -/
theorem complex_via_minor {p : ℕ} [Fact p.Prime] (M : Matrix I J ℤ)
    (test : Function.Injective (M.map (fun a => (a : ZMod p))).mulVec) :
    Function.Injective (M.map (fun a => (a : ℂ))).mulVec := by
  classical
  obtain ⟨a,good⟩ := (injective_mod_iff_minor _).mp test
  apply (injective_iff_minor _).mpr
  refine ⟨a,?_⟩
  rw [Matrix.submatrix_map,← Int.cast_det]
  exact Int.cast_ne_zero.mpr (fun zero => good (by rw [zero]; exact dvd_zero _))

end ColumnRank

end Nonclassical.Incidence
