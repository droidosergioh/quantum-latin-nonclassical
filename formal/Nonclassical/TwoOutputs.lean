module

public import Nonclassical.ReductionCounts

/-!
# The two-output deficit

For two distinct nonclassical outputs there is a cell on no full
transversal of either. In the range n < 2(t+1), the multiplicity
bounds force at least three rows missing both of its rays.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {s : Square n} {i j : Fin t}

/-- A missing ray cannot be full. No singleton assumption is needed. -/
theorem IsSquare.fewer_full (hs : IsSquare s) (nc : IsNonclassical s) :
    (fullRays s).card < n := by
  obtain ⟨x,r,miss⟩ := (nonclassical_iff_missing s).mp nc
  have out : x.2 ∉ fullCols s x.1 := by
    intro hin
    exact (hs.full_visits (y := x) (mem_fullCols.mp hin) r).elim miss
  rw [hs.fullRays_card x.1]
  exact (card_lt_univ_of_notMem out).trans_eq (Fintype.card_fin n)

namespace IsFamily
variable (h : IsFamily v)
include h

/-- Charge the actual support size on an arbitrary subset of outputs,
and one on every remaining output. -/
theorem subset_cost (A : Finset (Fin t)) (x : Cell n) {r : Fin n} (hr : r ≠ x.1) :
    t + ∑ k ∈ A, (support (v k) x r).card ≤ n - 1 + A.card := by
  obtain ⟨sub,card⟩ := h.packing x hr
  have le := card_le_card sub
  rw [card,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  change (∑ k, (support (v k) x r).card) ≤ n - 1 at le
  have split := sum_sdiff (f := fun k => (support (v k) x r).card) (subset_univ A)
  have size := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,Fintype.card_fin] at size
  have low := sum_le_sum (s := univ \ A) (f := fun _ => 1)
    (g := fun k => (support (v k) x r).card)
    (fun k _ => card_pos.mpr ((h.square k).support_nonempty x r))
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at low
  omega

/-- The extension of (cost) to any collection of rays missed by a
common row, with a real lower bound on expansion size. -/
theorem missing_cost (A : Finset (Fin t)) (x : Cell n) {r : Fin n}
    (hr : r ≠ x.1) (miss : ∀ k ∈ A, r ∈ missingRows (v k) x)
    {w : ℝ} (hw : ∀ k ∈ A, ∀ (y : Cell n) (q : Fin n),
      (∀ a, ray (v k y) ≠ ray (v k (q,a))) → w ≤ ((support (v k) y q).card : ℝ)) :
    (t : ℝ) + A.card * (w - 1) ≤ n - (1 : ℝ) := by
  have low : (A.card : ℝ) * w ≤ ∑ k ∈ A, ((support (v k) x r).card : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun k hk => hw k hk x r (mem_missingRows.mp (miss k hk)))
  have high : (t : ℝ) + (∑ k ∈ A, ((support (v k) x r).card : ℝ)) ≤
      ((n - 1 : ℕ) : ℝ) + A.card := by exact_mod_cast h.subset_cost A x hr
  rw [Nat.cast_sub x.1.pos, Nat.cast_one] at high
  linarith only [low,high]

/-- At every partial ray, 2tm ≤ (b-1)(n-3) and hence 2m+3 ≤ n. -/
theorem partial_half (small : n < 2 * (t + 1)) (i : Fin t) (x : Cell n)
    (hm : mult (v i) x < n) :
    2 * t * mult (v i) x ≤ (n - t - 1) * (n - 3) ∧ 2 * mult (v i) x + 3 ≤ n := by
  have someRow : 0 < (missingRows (v i) x).card := by
    rw [(h.square i).missing_card]; omega
  obtain ⟨r,hr⟩ := card_pos.mp someRow
  have gap := (missing_bound i.pos h i x r (mem_missingRows.mp hr)).1
  have p := h.partial_bound i x (h.row_three small i) hm
  norm_num [denominator] at p
  have le : 2 * t * (mult (v i) x : ℝ) ≤ ((n : ℝ) - t - 1) * (n - 3 : ℝ) := by
    linarith only [p]
  have first : 2 * t * mult (v i) x ≤ (n - t - 1) * (n - 3) := by
    have e : (((n - t - 1 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) =
        ((n : ℝ) - t - 1) * (n - 3 : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - t), Nat.cast_sub (by omega : t ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)]
      norm_num
    rw [← e] at le
    exact_mod_cast le
  have step := first.trans (Nat.mul_le_mul_right (n - 3) (by omega : n - t - 1 ≤ t))
  rw [Nat.mul_comm 2 t, Nat.mul_assoc] at step
  have lo := Nat.le_of_mul_le_mul_left step i.pos
  exact ⟨first,by omega⟩

theorem common_missing_rows (small : n < 2 * (t + 1)) (ne : i ≠ j)
    (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) :
    ∃ x, 3 ≤ (missingRows (v i) x ∩ missingRows (v j) x).card := by
  have ci := (h.square i).fewer_full hi
  have cj := (h.square j).fewer_full hj
  have pos : 0 < (jointCells v i j).card := by
    rw [h.joint_count (by omega) ne]
    exact Nat.mul_pos (Nat.sub_pos_of_lt ci) (Nat.sub_pos_of_lt cj)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨a,b⟩ := mem_jointCells.mp hx
  have li := (h.partial_half small i x (lt_of_le_of_ne ((h.square i).mult_le x) a)).2
  have lj := (h.partial_half small j x (lt_of_le_of_ne ((h.square j).mult_le x) b)).2
  have e := card_union_add_card_inter (missingRows (v i) x) (missingRows (v j) x)
  rw [(h.square i).missing_card,(h.square j).missing_card] at e
  have le := card_le_univ (missingRows (v i) x ∪ missingRows (v j) x)
  rw [Fintype.card_fin] at le
  exact ⟨x,by omega⟩

end IsFamily

/-- The lower bound w may be real. Only missing rows enter the argument. -/
theorem p_two_width (h : IsFamily v) (small : n < 2 * (t + 1))
    (two : ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j))
    {w : ℝ} (hw : ∀ k (y : Cell n) (r : Fin n),
      (∀ a, ray (v k y) ≠ ray (v k (r,a))) → w ≤ ((support (v k) y r).card : ℝ)) :
    2 * w ≤ ((n - t : ℕ) : ℝ) + 1 := by
  obtain ⟨i,j,ne,hi,hj⟩ := two
  obtain ⟨x,many⟩ := h.common_missing_rows small ne hi hj
  obtain ⟨r,hr⟩ := card_pos.mp
    (show 0 < (missingRows (v i) x ∩ missingRows (v j) x).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hr
  have diff : r ≠ x.1 := by
    rintro rfl
    exact mem_missingRows.mp a x.2 rfl
  have both (k) (hk : k ∈ ({i,j} : Finset _)) : r ∈ missingRows (v k) x := by
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact a
    · exact b
  have cost := h.missing_cost {i,j} x diff both (fun k _ => hw k)
  rw [card_pair ne] at cost
  have gap := (upper i.pos h ⟨i,hi⟩).1
  rw [Nat.cast_sub (by omega : t ≤ n)]
  norm_num at cost
  linarith only [cost]

/-- In the range of the plane lemma, two nonclassical outputs need
a deficit of at least five. This also handles orders seven and eight. -/
theorem p_two_gap (h : IsFamily v) (small : n < 2 * (t + 1))
    (two : ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) : t + 5 ≤ n := by
  have e := p_two_width h small two (w := 3)
    (fun k y r miss => by exact_mod_cast h.row_three small k y r miss)
  have f : 5 ≤ n - t := by
    exact_mod_cast (show (5 : ℝ) ≤ ((n - t : ℕ) : ℝ) by linarith only [e])
  omega

/-- Proposition p:two, finite inequality. The strict gap makes both
natural subtractions agree with ordinary subtraction. -/
theorem p_two (h : IsFamily v)
    (two : ∃ i j, i ≠ j ∧ IsNonclassical (v i) ∧ IsNonclassical (v j)) :
    t + 2 < n ∧ 2 * t ^ 2 ≤ (n - t + 1) * (n - t - 2) ^ 2 := by
  obtain ⟨i,j,ne,hi,hj⟩ := two
  have gap := (upper i.pos h ⟨i,hi⟩).1
  refine ⟨gap,?_⟩
  by_cases small : n < 2 * (t + 1)
  · have den : 0 < (((n - t - 2 : ℕ) : ℝ) ^ 2) :=
      pow_pos (by exact_mod_cast (show 0 < n - t - 2 by omega)) 2
    have low (k) (y : Cell n) (r : Fin n)
        (miss : ∀ c, ray (v k y) ≠ ray (v k (r,c))) :
        (t : ℝ) ^ 2 / ((n - t - 2 : ℕ) : ℝ) ^ 2 ≤ (support (v k) y r).card := by
      apply (div_le_iff₀ den).mpr
      exact_mod_cast (missing_bound i.pos h k y r miss).2
    have e := p_two_width h small ⟨i,j,ne,hi,hj⟩ low
    rw [← mul_div_assoc] at e
    exact_mod_cast (div_le_iff₀ den).mp e
  · exact Nat.mul_le_mul (by omega : 2 ≤ n - t + 1)
      (Nat.pow_le_pow_left (by omega : t ≤ n - t - 2) 2)

/-- Set form with two distinct members. Extended cardinality guarantees
finiteness even without a separate lower bound on t. -/
theorem p_two_set {S : Set (Square n)} (card : S.encard = t)
    (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (two : {a ∈ S | IsNonclassical a}.Nontrivial) :
    t + 2 < n ∧ 2 * t ^ 2 ≤ (n - t + 1) * (n - t - 2) ^ 2 := by
  have fin := Set.finite_of_encard_eq_coe card
  have count : S.ncard = t := ENat.natCast_inj.mp (fin.cast_ncard_eq.trans card)
  let : Fintype S := fin.fintype
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans count)).symm
  let w : Family t n := fun i => (e i).val
  have h : IsFamily w := by
    refine ⟨fun i => hs _ (e i).property,?_⟩
    intro i j ne
    exact hp (e i).property (e j).property (fun he => ne (e.injective (Subtype.ext he)))
  obtain ⟨a,⟨ha,hna⟩,b,⟨hb,hnb⟩,ne⟩ := two
  obtain ⟨i,ei⟩ := e.surjective ⟨a,ha⟩
  obtain ⟨j,ej⟩ := e.surjective ⟨b,hb⟩
  have wi : w i = a := congrArg Subtype.val ei
  have wj : w j = b := congrArg Subtype.val ej
  refine p_two h ⟨i,j,?_,wi.symm ▸ hna,wj.symm ▸ hnb⟩
  intro eq
  exact ne (wi.symm.trans ((congrArg w eq).trans wj))

/-- Application of the width bound. This includes the two smaller
parameter pairs of p:reduce without using their multiplicity dichotomy. -/
theorem p_two_reduction (h : IsFamily v) (small : n < 2 * (t + 1)) (gap : n ≤ t + 4) :
    {i | IsNonclassical (v i)}.Subsingleton := by
  intro i hi j hj
  by_contra ne
  have large := p_two_gap h small ⟨i,j,ne,hi,hj⟩
  omega

end Nonclassical
