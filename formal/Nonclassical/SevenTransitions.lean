module

public import Nonclassical.TripleExclusion

/-! # Applying the support argument to the transitions of a quantum square -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition
variable {v : Family 3 7} {i : Fin 3} {s : Square 7} {r p a : Fin 7} {x : Cell 7}

def kept (s : Square 7) (r : Fin 7) := univ \ fullCols s r

lemma kept_card (hs : IsSquare s) (r : Fin 7) :
    (kept s r).card = 7 - (fullRays s).card := by
  rw [kept,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs.fullRays_card r]

lemma kept_iff : a ∈ kept s r ↔ mult s (r,a) ≠ 7 := by
  simp [kept,mem_fullCols]

lemma kept_sub (hs : IsSquare s) (ha : a ∈ kept s r) (p : Fin 7) :
    support s (r,a) p ⊆ kept s p := by
  intro b hb
  apply kept_iff.mpr
  intro full
  exact mass_ne.mpr (mem_support.mp hb) (hs.full_zero
    (lt_of_le_of_ne (hs.mult_le _) (kept_iff.mp ha)) full)

variable (h : IsFamily v)
include h

lemma kept_single (ha : a ∈ kept (v i) r) : mult (v i) (r,a) = 1 :=
  (multiplicity_seven h i _).resolve_right (kept_iff.mp ha)

lemma kept_min (ne : r ≠ p) (ha : a ∈ kept (v i) r) : 3 ≤ (support (v i) (r,a) p).card :=
  h.row_three (by decide) i _ _ (mem_missingRows.mp (missing_of_single (kept_single h ha) ne.symm))

lemma kept_max (i : Fin 3) (a : Fin 7) (ne : r ≠ p) : (support (v i) (r,a) p).card ≤ 4 :=
  support_bound h i (r,a) p ne

theorem window (i : Fin 3) (ne : r ≠ p) :
    Window (transition (v i) r p) (kept (v i) r) (kept (v i) p) where
  unitary := (h.square i).transition_unitary r p
  rows x hx := by rw [transition_row]; exact kept_sub (h.square i) hx _
  cols x hx := by rw [transition_col]; exact kept_sub (h.square i) hx _
  lr x hx := by rw [transition_row]; exact kept_min h ne hx
  lc x hx := by rw [transition_col]; exact kept_min h ne.symm hx
  ur x _ := by rw [transition_row]; exact kept_max h _ _ ne
  uc x _ := by rw [transition_col]; exact kept_max h _ _ ne.symm
  noOne a b ab := by
    rw [transition_col,transition_col]
    exact (h.square i).inter_ne_one
      ((h.square i).along_row (x := (p,a)) (y := (p,b)) (fun e => ab (congrArg Prod.snd e)) rfl) r
  block I J si sj left right := by
    simp only [transition_row] at left
    simp only [transition_col] at right
    exact forbidden_block h i ⟨si,sj,left,right⟩

lemma needed_bound (hx : mult (v i) x = 1) :
    3*(fullRays (v i)).card + (needed (v i) x).card ≤ 24 := by
  have cost := h.full_cost (i := i) (x := x) (by omega)
  norm_num at cost
  exact_mod_cast (show 3*((fullRays (v i)).card : ℝ) + (needed (v i) x).card ≤ 24 by
    linarith only [cost])

lemma two_full_tight (two : (fullRays (v i)).card = 2)
    (ne : r ≠ p) (ha : a ∈ kept (v i) r) : (support (v i) (r,a) p).card = 3 := by
  have hx := kept_single h ha
  have bound := needed_bound h hx
  have hw := h.row_three (by decide) i
  have low := needed_lower (h.square i) hw (r,a)
  have e : ∑ _w ∈ missingRows (v i) (r,a), 3 =
      ∑ w ∈ missingRows (v i) (r,a), (support (v i) (r,a) w).card := by
    rw [sum_const,Nat.nsmul_eq_mul,(h.square i).missing_card,← needed_card]
    omega
  have all := (sum_eq_sum_iff_of_le (s := missingRows (v i) (r,a))
    (f := fun _ => 3) (g := fun w => (support (v i) (r,a) w).card)
    (fun w hw' => hw _ w (mem_missingRows.mp hw'))).mp e
  exact (all p (missing_of_single hx ne.symm)).symm

theorem not_two (i : Fin 3) : (fullRays (v i)).card ≠ 2 := by
  intro two
  have hs := h.square i
  have card (r) : (kept (v i) r).card = 5 := by rw [kept_card hs,two]
  exact hs.no_five 0 1 _ _ (card 0) (card 1) (fun _ ha => kept_sub hs ha _)
    (fun _ ha => two_full_tight h two (by decide) ha)
    (fun _ hb => (two_full_tight h two (by decide) hb).le)

/-- Count the sizes of all six retained supports of one transition. -/
lemma six_lower (one : (fullRays (v i)).card = 1) (ne : r ≠ p) :
    22 ≤ ∑ a ∈ kept (v i) r, (support (v i) (r,a) p).card := by
  have card (r) : (kept (v i) r).card = 6 := by rw [kept_card (h.square i),one]
  have large : Large (kept (v i) r) (kept (v i) p) :=
    ⟨(card r).ge,(card r).le.trans (by decide),(card r).trans (card p).symm⟩
  let S := triples (transition (v i) r p) (kept (v i) r)
  have few : S.card ≤ 2 := (window h i ne).triple_count large
  have each (a) (ha : a ∈ kept (v i) r) :
      4 ≤ (support (v i) (r,a) p).card + if a ∈ S then 1 else 0 := by
    have low := kept_min h ne ha
    split
    · omega
    · rename_i hn
      have no : (support (v i) (r,a) p).card ≠ 3 := fun e =>
        hn (mem_filter.mpr ⟨ha,by rw [transition_row,e]⟩)
      omega
  have le := sum_le_sum each
  have sub : S ⊆ kept (v i) r := filter_subset _ _
  rw [sum_const,Nat.nsmul_eq_mul,card,sum_add_distrib,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr sub] at le
  omega

/-- If there were one full ray, averaging over transitions would require
more weight-three rows than are possible. -/
theorem not_one (i : Fin 3) : (fullRays (v i)).card ≠ 1 := by
  intro one
  let U := (univ : Finset (Fin 7)).erase 0
  have size : U.card = 6 := by simp [U]
  have card : (kept (v i) 0).card = 6 := by rw [kept_card (h.square i),one]
  have each (a) (ha : a ∈ kept (v i) 0) :
      ∑ p ∈ U, (support (v i) (0,a) p).card ≤ 21 := by
    have hx := kept_single h ha
    have sub : U ⊆ missingRows (v i) (0,a) :=
      fun p hp => missing_of_single hx (mem_erase.mp hp).1
    have eq := eq_of_subset_of_card_le sub (by rw [(h.square i).missing_card,hx,size])
    rw [eq,← needed_card]
    have := needed_bound h hx
    omega
  have hi := sum_le_sum each
  have lo := sum_le_sum (s := U) (fun p hp => six_lower h one
    (show (0 : Fin 7) ≠ p from (mem_erase.mp hp).1.symm))
  rw [sum_const,Nat.nsmul_eq_mul,card,sum_comm] at hi
  rw [sum_const,Nat.nsmul_eq_mul,size] at lo
  omega

theorem no_full (nc : IsNonclassical (v i)) : (fullRays (v i)).card = 0 := by
  have := full_seven h i nc
  have := not_two h i
  have := not_one h i
  omega

def WeightFour (s : Square 7) : Prop :=
  ∀ r p a, r ≠ p → (support s (r,a) p).card = 4

theorem weight_four (nc : IsNonclassical (v i)) : WeightFour (v i) := by
  intro r p a ne
  have card (r) : (kept (v i) r).card = 7 := by rw [kept_card (h.square i),no_full h nc]
  have all : kept (v i) r = univ := eq_univ_of_card _ ((card r).trans (Fintype.card_fin _).symm)
  have ha : a ∈ kept (v i) r := by rw [all]; exact mem_univ _
  have low := kept_min h ne ha
  have hi := kept_max h i a ne
  have no : (support (v i) (r,a) p).card ≠ 3 :=
    fun e => (window h i ne).no_triple (card r) (card p) ha (by rw [transition_row,e])
  omega

end Nonclassical.Seven
