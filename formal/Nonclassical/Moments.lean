module

public import Nonclassical.Occurrences
import Mathlib.Data.Nat.Choose.Cast

/-!
# Projection counts and equality cases

We use the ordered cross terms in the square of a sum. The second-moment
argument sums an explicit nonnegative error, recording the equality
conditions at the same time. The inclusion-exclusion estimate is algebraic.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset

namespace Moment
variable {J : Type} [DecidableEq J]

def cross (D : Finset J) (f : J → ℝ) :=
  (∑ j ∈ D, f j) ^ 2 - ∑ j ∈ D, f j ^ 2

lemma cross_eq (D : Finset J) (f : J → ℝ) :
    cross D f = ∑ j ∈ D, ∑ k ∈ D.erase j, f j * f k := by
  have e (j) (hj : j ∈ D) :
      ∑ k ∈ D.erase j, f j * f k = f j * (∑ k ∈ D, f k) - f j ^ 2 := by
    rw [← mul_sum, sum_erase_eq_sub hj]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, cross, sq]

lemma cross_nonneg {D : Finset J} {f : J → ℝ} (hn : ∀ j ∈ D, 0 ≤ f j) : 0 ≤ cross D f := by
  rw [cross_eq]
  exact sum_nonneg (fun j hj => sum_nonneg (fun k hk =>
    mul_nonneg (hn j hj) (hn k (mem_erase.mp hk).2)))

/-- Two-term inclusion-exclusion for numbers between zero and one. -/
lemma inclusion (D : Finset J) (f : J → ℝ) (hn : ∀ j ∈ D, 0 ≤ f j)
    (hu : ∀ j ∈ D, f j ≤ 1) : 2 * ((∑ j ∈ D, f j) - 1) ≤ cross D f := by
  induction D using Finset.induction_on with
  | empty => norm_num [cross]
  | @insert a D ha ih =>
    have hn' (j) (hj : j ∈ D) := hn j (mem_insert_of_mem hj)
    have hu' (j) (hj : j ∈ D) := hu j (mem_insert_of_mem hj)
    have add : cross (insert a D) f = cross D f + 2 * f a * (∑ j ∈ D, f j) := by
      simp only [cross, sum_insert ha]
      ring
    rw [add, sum_insert ha]
    rcases le_total (∑ j ∈ D, f j) 1 with h | h
    · have hp := mul_nonneg (sub_nonneg.mpr (hu a (mem_insert_self _ _))) (sub_nonneg.mpr h)
      linarith only [hp, cross_nonneg hn']
    · have hp := mul_le_mul_of_nonneg_left h (hn a (mem_insert_self _ _))
      linarith only [hp, ih hn' hu']

omit [DecidableEq J]

def deficit (c k : ℝ) (D : Finset J) (f : J → ℝ) : ℝ :=
  (c * (∑ j ∈ D, f j) - k) ^ 2 + c ^ 2 * ∑ j ∈ D, f j * (1 - f j)

lemma deficit_eq (c k : ℝ) (D : Finset J) (f : J → ℝ) :
    deficit c k D f =
      (c ^ 2 - 2 * c * k) * (∑ j ∈ D, f j) + c ^ 2 * cross D f + k ^ 2 := by
  have e : ∑ j ∈ D, f j * (1 - f j) = (∑ j ∈ D, f j) - ∑ j ∈ D, f j ^ 2 := by
    simp only [mul_sub, mul_one, ← sq, sum_sub_distrib]
  rw [deficit, e, cross]
  ring

lemma deficit_nonneg (c k : ℝ) {D : Finset J} {f : J → ℝ}
    (hn : ∀ j ∈ D, 0 ≤ f j) (hu : ∀ j ∈ D, f j ≤ 1) : 0 ≤ deficit c k D f :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sum_nonneg
    (fun j hj => mul_nonneg (hn j hj) (sub_nonneg.mpr (hu j hj)))))

lemma deficit_zero {c k : ℝ} {D : Finset J} {f : J → ℝ} (hc : 0 < c)
    (hn : ∀ j ∈ D, 0 ≤ f j) (hu : ∀ j ∈ D, f j ≤ 1) (he : deficit c k D f = 0) :
    c * (∑ j ∈ D, f j) = k ∧ ∀ j ∈ D, f j = 0 ∨ f j = 1 := by
  have nn (j) (hj : j ∈ D) := mul_nonneg (hn j hj) (sub_nonneg.mpr (hu j hj))
  obtain ⟨e,g⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sum_nonneg nn))).mp he
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp e),fun j hj => ?_⟩
  have gz := (mul_eq_zero.mp g).resolve_left (pow_ne_zero 2 hc.ne')
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp gz j hj)).imp_right
    (fun e => (sub_eq_zero.mp e).symm)

end Moment

variable {n t : ℕ} {v : Family t n}

/-- b - 1 + tm = (n-1) + t(m-1). -/
def denominator (n t m : ℕ) : ℝ := (n : ℝ) - t - 1 + t * m

def capacity (n t m : ℕ) : ℝ :=
  ((n : ℝ) - m) * (1 + ((n : ℝ) - 1) * (n - (t : ℝ) - 1) / denominator n t m)

def excess (v : Family t n) (i : Fin t) (x z : Cell n) : ℝ :=
  Moment.deficit ((n : ℝ) - 1) (denominator n t (mult (v i) x))
    (competitors i) (fun j => q v i x j z)

lemma denominator_pos {m : ℕ} (hm : 0 < m) (hmn : m < n) (t : ℕ) :
    0 < denominator n t m := by
  have e : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have e' : (m : ℝ) < n := by exact_mod_cast hmn
  unfold denominator
  linarith only [e,e',mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) t)]

namespace IsFamily
variable (h : IsFamily v)
include h

lemma sum_rMass (i : Fin t) (x : Cell n) :
    ∑ z ∈ active v i x, rMass v i x z =
      ((t : ℝ) + 1) * (((n : ℝ) - 1) * mult (v i) x) := by
  simp only [rMass]
  rw [sum_comm, sum_congr rfl (fun _ hj => h.sum_q hj x), sum_const,
    card_competitors, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma sum_cross (i : Fin t) (x : Cell n) :
    ∑ z ∈ active v i x, Moment.cross (competitors i) (fun j => q v i x j z) =
      ((t : ℝ) + 1) * t * ((mult (v i) x : ℝ) ^ 2 - mult (v i) x) := by
  simp only [Moment.cross_eq]
  rw [sum_comm]
  have e (j : Coord t) (hj : j ∈ competitors i) :
      ∑ z ∈ active v i x, ∑ k ∈ (competitors i).erase j, q v i x j z * q v i x k z =
        t * ((mult (v i) x : ℝ) ^ 2 - mult (v i) x) := by
    rw [sum_comm, sum_congr rfl (fun _ hk =>
      h.sum_q_mul hj (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm x),
      sum_const, card_erase_of_mem hj, card_competitors, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [sum_congr rfl e, sum_const, card_competitors, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]

lemma excess_nonneg (i : Fin t) (x z : Cell n) : 0 ≤ excess v i x z :=
  Moment.deficit_nonneg _ _ (fun _ _ => q_nonneg _ _ _ _ _) (fun _ hj => h.q_le hj x z)

lemma active_cast (i : Fin t) (x : Cell n) :
    ((active v i x).card : ℝ) = (n : ℝ) ^ 2 - mult (v i) x - (free v i x).card := by
  have e : ((active v i x).card : ℝ) + (free v i x).card + mult (v i) x = (n : ℝ) ^ 2 := by
    exact_mod_cast h.partition_card i x
  linarith only [e]

/-- Summing the error gives an identity before any division or estimate. -/
lemma sum_excess (i : Fin t) (x : Cell n) :
    ∑ z ∈ active v i x, excess v i x z =
      denominator n t (mult (v i) x) *
        (denominator n t (mult (v i) x) * ((active v i x).card : ℝ) -
          ((t : ℝ) + 1) * mult (v i) x * ((n : ℝ) - 1) ^ 2) := by
  simp only [excess, Moment.deficit_eq, sum_add_distrib, ← mul_sum]
  rw [show (∑ z ∈ active v i x, ∑ j ∈ competitors i, q v i x j z) =
      ∑ z ∈ active v i x, rMass v i x z from rfl, h.sum_rMass, h.sum_cross,
      sum_const, nsmul_eq_mul]
  unfold denominator
  ring

lemma capacity_identity (i : Fin t) (x : Cell n) (hm : mult (v i) x < n) :
    ∑ z ∈ active v i x, excess v i x z =
      denominator n t (mult (v i) x) ^ 2 *
        (capacity n t (mult (v i) x) - (free v i x).card) := by
  have hk := (denominator_pos (mult_pos _ _) hm t).ne'
  rw [h.sum_excess, h.active_cast, capacity]
  field_simp
  unfold denominator
  ring

/-- Upper bound in (multi), expressed over the reals to preserve division. -/
theorem free_upper (i : Fin t) (x : Cell n) (hm : mult (v i) x < n) :
    ((free v i x).card : ℝ) ≤ capacity n t (mult (v i) x) := by
  have hk := denominator_pos (mult_pos _ _) hm t
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left (pow_pos hk 2)).mp
  rw [← h.capacity_identity i x hm]
  exact sum_nonneg (fun _ _ => h.excess_nonneg i x _)

/-- Equality forces each projection to be zero or one everywhere. The
total on the cells outside S and R is the same at every such cell. -/
theorem free_upper_eq (i : Fin t) (x : Cell n) (hm : mult (v i) x < n)
    (he : ((free v i x).card : ℝ) = capacity n t (mult (v i) x)) :
    (∀ j ∈ competitors i, ∀ z, q v i x j z = 0 ∨ q v i x j z = 1) ∧
    ∀ z ∈ active v i x, ((n : ℝ) - 1) * rMass v i x z = denominator n t (mult (v i) x) := by
  have hn : 0 < (n : ℝ) - 1 := sub_pos.mpr (by
    exact_mod_cast (show 1 < n from lt_of_le_of_lt (mult_pos _ _) hm))
  have all := h.capacity_identity i x hm
  rw [he, sub_self, mul_zero] at all
  have each := (sum_eq_zero_iff_of_nonneg (fun z _ => h.excess_nonneg i x z)).mp all
  have localEq (z) (hz : z ∈ active v i x) :=
    Moment.deficit_zero (k := denominator n t (mult (v i) x))
      (D := competitors i) (f := fun j => q v i x j z) hn
      (fun _ _ => q_nonneg _ _ _ _ _) (fun _ hj => h.q_le hj x z) (each z hz)
  refine ⟨?_,fun z hz => (localEq z hz).1⟩
  intro j hj z
  by_cases hs : z ∈ occ (v i) x
  · exact Or.inr (h.q_on hj hs)
  by_cases hr : z ∈ free v i x
  · exact Or.inl (free_iff.mp hr j hj)
  exact (localEq z (mem_active.mpr ⟨hs,hr⟩)).2 j hj

/-- The second upper bound (multi2), with d(d-1)/2 in place of choose(d,2). -/
theorem free_upper₂ (i : Fin t) (x : Cell n) :
    ((free v i x).card : ℝ) ≤ (n : ℝ) ^ 2 - mult (v i) x -
      ((t : ℝ) + 1) * (n - (1 : ℝ)) * mult (v i) x +
      ((t : ℝ) + 1) * t / 2 * mult (v i) x * (mult (v i) x - (1 : ℝ)) := by
  have e := sum_le_sum (s := active v i x) (fun z _ =>
    Moment.inclusion (competitors i) (fun j => q v i x j z)
      (fun _ _ => q_nonneg _ _ _ _ _) (fun _ hj => h.q_le hj x z))
  rw [← mul_sum, sum_sub_distrib,
    show (∑ z ∈ active v i x, ∑ j ∈ competitors i, q v i x j z) =
      ∑ z ∈ active v i x, rMass v i x z from rfl,
    h.sum_rMass, sum_const, nsmul_eq_mul, h.sum_cross, h.active_cast] at e
  linarith only [e]

/-- Cancel the positive number of missing rows to bound a partial multiplicity. -/
theorem partial_bound (i : Fin t) (x : Cell n) {w : ℕ} (hw : RowBound (v i) w)
    (hm : mult (v i) x < n) :
    ((w : ℝ) - 1) * denominator n t (mult (v i) x) ≤
      ((n : ℝ) - 1) * (n - (t : ℝ) - 1) := by
  have pos : 0 < (n : ℝ) - mult (v i) x := sub_pos.mpr (by exact_mod_cast hm)
  have lower : (w : ℝ) * ((n - mult (v i) x : ℕ) : ℝ) ≤ (free v i x).card := by
    exact_mod_cast h.free_lower i x hw
  rw [Nat.cast_sub hm.le, mul_comm] at lower
  have upper := h.free_upper i x hm
  rw [capacity] at upper
  have b := le_of_mul_le_mul_left (lower.trans upper) pos
  apply (le_div_iff₀ (denominator_pos (mult_pos _ _) hm t)).mp
  linarith only [b]

end IsFamily

/-- Lemma l:mult in one statement. The lower bound needs only the
missing rows of the specified output. The equality case gives the
actual constant value of r on the complement of S ∪ R. -/
theorem l_mult (h : IsFamily v) (i : Fin t) (x : Cell n) {w : ℕ}
    (hw : RowBound (v i) w) (hm : mult (v i) x < n) :
    let m := mult (v i) x
    let d := t + 1
    let b := (n : ℝ) - t
    let R := free v i x
    let K := b - 1 + (t : ℝ) * m
    let U := ((n : ℝ) - m) * (1 + ((n : ℝ) - 1) * (b - 1) / K)
    w * (n - m) ≤ R.card ∧
    (R.card : ℝ) ≤ U ∧
    (R.card : ℝ) ≤ (n : ℝ) ^ 2 - m - d * ((n : ℝ) - 1) * m +
      (d.choose 2 : ℝ) * m * ((m : ℝ) - 1) ∧
    ((R.card : ℝ) = U →
      (∀ j ∈ competitors i, ∀ z, q v i x j z = 0 ∨ q v i x j z = 1) ∧
      ∀ z ∉ occ (v i) x ∪ R, rMass v i x z = K / ((n : ℝ) - 1)) := by
  refine ⟨h.free_lower i x hw,h.free_upper i x hm,?_,?_⟩
  · rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact h.free_upper₂ i x
  · intro equality
    obtain ⟨binary,total⟩ := h.free_upper_eq i x hm equality
    refine ⟨binary, ?_⟩
    intro z hz
    have pos : 1 < (n : ℝ) := by
      exact_mod_cast (show 1 < n from lt_of_le_of_lt (mult_pos _ _) hm)
    apply (eq_div_iff (sub_pos.mpr pos).ne').mpr
    rw [mul_comm]
    exact total z (mem_active.mpr (not_or.mp (mt mem_union.mpr hz)))

end Nonclassical
