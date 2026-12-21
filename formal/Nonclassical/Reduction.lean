module

public import Nonclassical.ReductionCounts
public import Nonclassical.Three
public import Nonclassical.GridBlocks
public import Nonclassical.RemainingLabels

/-!
# Reduction to at most one nonclassical output

At order nine, fix any two distinct nonclassical outputs. A full ray in
either leads to an impossible column in a unitary transition. With all
rays single, every transition has weight three, also impossible. The other
two orders use the singleton count alone.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset

namespace Nine
variable {v : Family 4 9} {i j : Fin 4} (h : IsFamily v)
include h

lemma single_if_no_full (empty : (fullRays (v i)).card = 0) (x : Cell 9) :
    mult (v i) x = 1 := by
  apply (multiplicity_nine h i x).resolve_right
  intro full
  have pos := card_pos.mpr (show (fullRays (v i)).Nonempty from
    ⟨ray (v i x),mem_fullRays.mpr ⟨x,full,rfl⟩⟩)
  omega

/-- If two distinct outputs are nonclassical, the second has no full ray.
When both have full rays, use their intersection. Otherwise apply l:three
to the first output. -/
theorem no_full (ne : i ≠ j) (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) :
    (fullRays (v j)).card = 0 := by
  by_contra nonempty
  obtain ⟨y,hy,both⟩ := choose_full h ne (Nat.pos_of_ne_zero nonempty)
  obtain ⟨r,hr,many⟩ := positions_many h ne hj hy
  have hit := fun c (hc : c ∈ positions v i j y r) => positions_hit h ne hy hr hc
  by_cases pos : 0 < (fullRays (v i)).card
  · have cap := full_nine h i hi
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (positions v i j y r).card by omega)
    have m := (mem_jointCols.mp (mem_erase.mp (mem_sdiff.mp hc).1).2).1
    have low := lt_of_le_of_ne ((h.square i).mult_le (r,c)) m
    exact mass_ne.mpr (mem_support.mp (hit c hc).2) ((h.square i).full_zero low (both pos))
  · have empty := Nat.eq_zero_of_not_pos pos
    have cols (b : Fin 9) : 3 ≤ (Transition.col (transition (v i) r y.1) b).card := by
      rw [transition_col]
      have m := single_if_no_full h empty (y.1,b)
      exact h.row_three (by decide) i (y.1,b) r
        (mem_missingRows.mp (missing_of_single m hr))
    have cap := Transition.three ((h.square i).transition_unitary r y.1)
      cols y.2 (positions v i j y r)
      (fun c hc => by rw [transition_row]; exact (hit c hc).2)
      (fun c hc => by rw [transition_row]; exact (hit c hc).1)
    omega

end Nine

theorem reduce_nine {v : Family 4 9} (h : IsFamily v) {i j : Fin 4}
    (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) : i = j := by
  by_contra ne
  have si := Nine.single_if_no_full h (Nine.no_full h (Ne.symm ne) hj hi)
  have sj := Nine.single_if_no_full h (Nine.no_full h ne hi hj)
  apply Nine.no_all_three (h.square i)
  intro x r hr
  exact (Nine.simultaneous h ne (si x) (sj x) hr).1

variable {n t : ℕ} {v : Family t n}

/-- Proposition p:reduce. In a family of the given size and order,
any two nonclassical outputs have the same index. -/
theorem p_reduce (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) {i j : Fin t}
    (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) : i = j := by
  rcases param with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact reduce_seven h hi hj
  · exact reduce_eight h hi hj
  · exact reduce_nine h hi hj

theorem at_most_one (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) : {i | IsNonclassical (v i)}.Subsingleton :=
  fun _ hi _ hj => p_reduce param h hi hj

/-- If one nonclassical output is specified, all others are classical
in the basis and phase sense. -/
theorem others_classical (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) {i : Fin t} (hi : IsNonclassical (v i)) :
    ∀ j, j ≠ i → IsClassical (v j) :=
  fun j ne => (classical_iff (h.square j)).mpr (fun hj => ne (p_reduce param h hj hi))

/-- The same result for a literal set of t pairwise orthogonal squares. -/
theorem p_reduce_set (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    {S : Set (Square n)} (card : S.ncard = t)
    (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal) :
    {a ∈ S | IsNonclassical a}.Subsingleton := by
  have pos : 0 < t := by omega
  let : Fintype S := (Set.finite_of_ncard_pos (pos.trans_eq card.symm)).fintype
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans card)).symm
  let w : Family t n := fun i => (e i).val
  have h : IsFamily w := by
    refine ⟨fun i => hs _ (e i).property,?_⟩
    intro i j ne
    exact hp (e i).property (e j).property (fun he => ne (e.injective (Subtype.ext he)))
  rintro a ⟨ha,hna⟩ b ⟨hb,hnb⟩
  obtain ⟨i,ei⟩ := e.surjective ⟨a,ha⟩
  obtain ⟨j,ej⟩ := e.surjective ⟨b,hb⟩
  have wi : w i = a := congrArg Subtype.val ei
  have wj : w j = b := congrArg Subtype.val ej
  rw [← wi] at hna
  rw [← wj] at hnb
  exact wi.symm.trans ((congrArg w (p_reduce param h hna hnb)).trans wj)

/-- Designate a possible exceptional index. All remaining coordinates,
including both grid labels, then have simultaneous classical labels.
In the all-classical case the distinguished index can be chosen freely. -/
theorem p_reduce_labels (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) :
    ∃ i : Fin t, ∃ B L a, (∀ j, IsNonclassical (v j) → j = i) ∧ LabelsOutside v i B L a := by
  have pick : ∃ i : Fin t, ∀ j, IsNonclassical (v j) → j = i := by
    by_cases some : ∃ i, IsNonclassical (v i)
    · obtain ⟨i,hi⟩ := some
      exact ⟨i,fun _ hj => p_reduce param h hj hi⟩
    · exact ⟨⟨0,by omega⟩,fun j hj => False.elim (some ⟨j,hj⟩)⟩
  obtain ⟨i,exception⟩ := pick
  have others (j) (ne : j ≠ i) : IsClassical (v j) :=
    (classical_iff (h.square j)).mpr (fun hj => ne (exception j hj))
  obtain ⟨B,L,a,e⟩ := h.labels_outside others
  exact ⟨i,B,L,a,exception,e⟩

end Nonclassical
