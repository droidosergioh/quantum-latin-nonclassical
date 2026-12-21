module

public import Nonclassical.ColumnBound
public import Nonclassical.IntegerMinors
public import Nonclassical.IncidenceSize
public import Mathlib.Tactic.NormNum.Prime

/-!
# Exact modular ranks for support pruning

At order eight with four coordinates the common allowed set has twenty
points. Every square minor has absolute determinant at most 4^10, so
reduction at the stated large prime preserves ranks even after deletion.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n p : ℕ} {A : Table d n} {x y : Cell n}

lemma column_sq (A : Table d n) (x y : Cell n) (w : ↥(B A x y)) :
    ∑ l, (incidence A x y l w : ℝ)^2 = d := by
  have entry (l : Line d n) : (incidence A x y l w : ℝ)^2 =
      if A l.1 w.val = l.2 then 1 else 0 := by
    by_cases eq : A l.1 w.val = l.2 <;> simp [incidence,eq]
  simp_rw [entry]
  rw [Fintype.sum_prod_type]
  simp

/-- All minors of order r, with arbitrary subsets of rows and columns. -/
theorem incidence_minor_sq (hd : 0 < d) (r : ℕ) (rows : Fin r ↪ Line d n)
    (cols : Fin r ↪ ↥(B A x y)) :
    ((incidence A x y).submatrix rows cols).det.natAbs ^ 2 ≤ d ^ r := by
  have bound (j : Fin r) :
      ∑ i, (((incidence A x y).submatrix rows cols) i j : ℝ)^2 ≤ d := by
    have le := sum_le_sum_of_subset_of_nonneg
      (f := fun l => (incidence A x y l (cols j) : ℝ)^2)
      (subset_univ (univ.map rows)) (fun l _ _ => sq_nonneg _)
    rw [sum_map,column_sq] at le
    exact le
  simpa only [Fintype.card_fin] using integer_det_sq_bound _ hd bound

theorem small_incidence_minors (hd : 0 < d) (size : d ^ (B A x y).card < p ^ 2) :
    SmallMinors (incidence A x y) p := by
  intro r rows cols
  have le := Fintype.card_le_of_injective cols cols.injective
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (lt_of_le_of_lt ((incidence_minor_sq hd r rows cols).trans (Nat.pow_le_pow_right hd le)) size)

theorem sound_mod [Fact p.Prime] (oa : IsOA A) (hd : 2 ≤ d)
    (size : d ^ ((n-d)*(n-d+1)) < p ^ 2) : Sound A (Possible (ZMod p) A) := by
  intro z x y c
  exact (possible_mod_iff A z x y (small_incidence_minors (by omega)
    (by rw [oa.sizeB hd c]; exact size))).mp

/-- A rank-only version of the positional test. -/
def PreservesRank (K : Type) [Ring K] (A : Table d n) : Test n :=
  fun z x y => ∃ hz : z ∈ B A x y,
    (deleteColumn (over K A x y) ⟨z,hz⟩).rank = (over K A x y).rank

theorem preservesRank_eq (K : Type) [Field K] (A : Table d n) :
    PreservesRank K A = Possible K A := by
  funext z x y
  exact propext (possible_iff_rank K A z x y).symm

lemma sound_rat (A : Table d n) : Sound A (PreservesRank ℚ A) := by
  rw [preservesRank_eq]
  exact fun z x y _ => (possible_rat_iff A z x y).mpr

/-- For sufficiently large prime modulus the stable sets are identical.
Only collinear inputs to the test matter. -/
theorem core_mod [Fact p.Prime] (oa : IsOA A) (hd : 2 ≤ d)
    (size : d ^ ((n-d)*(n-d+1)) < p ^ 2) :
    core A (Possible ℂ A) = core A (PreservesRank (ZMod p) A) := by
  rw [preservesRank_eq]
  apply Subset.antisymm (core_mono (sound_mod oa hd size))
  apply core_mono
  intro z x y c
  exact (possible_mod_iff A z x y (small_incidence_minors (by omega)
    (by rw [oa.sizeB hd c]; exact size))).mpr

namespace Eight
variable {A : Table 4 8} {x y : Cell 8}

/-- Kernel-checked primality. -/
theorem prime : Nat.Prime 10000019 := by norm_num

theorem minor_bound (oa : IsOA A) (c : Collinear A x y) (r : ℕ)
    (rows : Fin r ↪ Line 4 8) (cols : Fin r ↪ ↥(B A x y)) :
    ((incidence A x y).submatrix rows cols).det.natAbs ≤ 4^10 := by
  have le := Fintype.card_le_of_injective cols cols.injective
  rw [Fintype.card_fin,Fintype.card_coe,oa.sizeB (by decide) c] at le
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (incidence_minor_sq (by decide) r rows cols).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 4) le).trans (by decide))

theorem small_minors (oa : IsOA A) (c : Collinear A x y) :
    SmallMinors (incidence A x y) 10000019 :=
  fun r rows cols => lt_of_le_of_lt (minor_bound oa c r rows cols) (by decide)

/-- Both the original matrix and any one-column deletion. -/
theorem exact_ranks (oa : IsOA A) (c : Collinear A x y) :
    (over ℂ A x y).rank = (over (ZMod 10000019) A x y).rank ∧
    ∀ w, (deleteColumn (over ℂ A x y) w).rank =
      (deleteColumn (over (ZMod 10000019) A x y) w).rank := by
  have : Fact (Nat.Prime 10000019) := ⟨prime⟩
  have small := small_minors oa c
  exact ⟨small.rank_eq ℂ,fun w => (small.delete w).rank_eq ℂ⟩

theorem position (oa : IsOA A) (c : Collinear A x y) (z : Cell 8) :
    Possible ℂ A z x y ↔ PreservesRank (ZMod 10000019) A z x y := by
  have : Fact (Nat.Prime 10000019) := ⟨prime⟩
  rw [preservesRank_eq]
  exact possible_mod_iff A z x y (small_minors oa c)

theorem same_core (oa : IsOA A) :
    core A (Possible ℂ A) = core A (PreservesRank (ZMod 10000019) A) := by
  have : Fact (Nat.Prime 10000019) := ⟨prime⟩
  exact core_mod (p := 10000019) oa (by decide) (by decide)

theorem sparse {s : Square 8} (oa : IsOA A) (h : Completion A s)
    (free : TriangleFree A (PreservesRank (ZMod 10000019) A)
      (core A (PreservesRank (ZMod 10000019) A))) : Sparse A s :=
  sparse_of_core h (fun z _ _ c => (position oa c z).mp) free

end Eight

end Nonclassical.Incidence
