module

public import Nonclassical.KernelSupport
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Kernel support is equivalent to rank-preserving column deletion -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {I J : Type*} {K : Type*} [Field K]

def deleteColumn {R : Type*} (M : Matrix I J R) (j : J) : Matrix I {i : J // i ≠ j} R :=
  M.submatrix id Subtype.val

variable [Fintype J] [DecidableEq J]

lemma separate_column (M : Matrix I J K) (j : J) (v : J → K) :
    M.mulVec v = (deleteColumn M j).mulVec (fun i => v i.val) + v j • M.col j := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  rw [← sum_erase_add _ _ (mem_univ j),sum_subtype (univ.erase j)
    (p := fun k => k ≠ j) (fun k => by simp),mul_comm (M i j)]
  rfl

theorem live_iff_span (M : Matrix I J K) (j : J) :
    Live M j ↔ M.col j ∈ Submodule.span K (Set.range (deleteColumn M j).col) := by
  rw [← Matrix.range_mulVecLin,LinearMap.mem_range]
  constructor
  · rintro ⟨v,hv,ne⟩
    rw [separate_column M j] at hv
    refine ⟨(v j)⁻¹ • (-(fun i : {i : J // i ≠ j} => v i.val)),?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul,Matrix.mulVec_neg,
      eq_neg_of_add_eq_zero_left hv,neg_neg,inv_smul_smul₀ ne]
  · rintro ⟨w,hw⟩
    let v (k : J) : K := if h : k ≠ j then w ⟨k,h⟩ else -1
    have row : (fun k : {i : J // i ≠ j} => v k.val) = w := by
      funext k
      simp [v,k.property]
    have atj : v j = -1 := by simp [v]
    refine ⟨v,?_,by rw [atj]; exact neg_ne_zero.mpr one_ne_zero⟩
    rw [separate_column M j,row,atj,← Matrix.mulVecLin_apply,hw,neg_one_smul,add_neg_cancel]

theorem live_iff_rank [Finite I] (M : Matrix I J K) (j : J) :
    Live M j ↔ (deleteColumn M j).rank = M.rank := by
  rw [live_iff_span,← Matrix.finrank_span_range_col,← Matrix.finrank_span_range_col]
  let S := Submodule.span K (Set.range (deleteColumn M j).col)
  let T := Submodule.span K (Set.range M.col)
  have incl : S ≤ T := by
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨k.val,rfl⟩
  have rest (k : J) (ne : k ≠ j) : M.col k ∈ S :=
    Submodule.subset_span (show M.col k ∈ Set.range (deleteColumn M j).col from
      ⟨⟨k,ne⟩,rfl⟩)
  change M.col j ∈ S ↔ Module.finrank K S = Module.finrank K T
  constructor
  · intro hj
    have rev : T ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases ne : k = j
      · subst k
        exact hj
      · exact rest k ne
    rw [le_antisymm incl rev]
  · intro ranks
    rw [Submodule.eq_of_le_of_finrank_le incl ranks.ge]
    exact Submodule.subset_span (Set.mem_range_self j)

theorem possible_iff_rank {d n : ℕ} (K : Type) [Field K] (A : Table d n) (z x y : Cell n) :
    Possible K A z x y ↔
      ∃ hz : z ∈ B A x y, (deleteColumn (over K A x y) ⟨z,hz⟩).rank =
        (over K A x y).rank := by
  unfold Possible
  exact exists_congr (fun _ => live_iff_rank _ _)

end Nonclassical.Incidence
