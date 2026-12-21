module

public import Nonclassical.Full
public import Nonclassical.Exceptional

/-!
# Multiplicities at orders 7, 8 and 9

This module assembles Proposition p:mult. The last case uses a double
count with one fixed row of the transition matrix between grid rows.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {s : Square n} {v : Family t n}

/-- Orthogonal vectors cannot have just one common nonzero coefficient
on an orthonormal basis. Here the vectors and the basis belong to a square. -/
theorem IsSquare.inter_ne_one (hs : IsSquare s) {x y : Cell n}
    (ho : inner ℂ (s x) (s y) = 0) (r : Fin n) :
    (support s x r ∩ support s y r).card ≠ 1 := by
  intro one
  obtain ⟨d,hd⟩ := card_eq_one.mp one
  have eq (c : Fin n) : crossTerm s x y (r,c) ≠ 0 ↔ c = d := by
    rw [← mem_singleton, ← hd, mem_inter, mem_support, mem_support, crossTerm_ne,
      mass_ne, mass_ne]
  obtain ⟨B,hB⟩ := hs.row r
  have sum : ∑ c, crossTerm s x y (r,c) = 0 := by
    have e := B.sum_inner_mul_inner (s x) (s y)
    rw [ho,hB] at e
    exact e
  rw [sum_eq_single_of_mem d (mem_univ _) (fun c _ hc =>
    not_ne_iff.mp (fun hn => hc ((eq c).mp hn)))] at sum
  exact (eq d).mpr rfl sum

/-- Count incidences between a finite set A and one fixed support T.
Every support N(a) meets T at least u times. Each member of T occurs
in at most w of the supports. -/
theorem intersection_bound {α β : Type} [DecidableEq β] (A : Finset α)
    (N : α → Finset β) (T : Finset β) {u w : ℕ}
    (lo : ∀ a ∈ A, u ≤ (T ∩ N a).card)
    (hi : ∀ b ∈ T, (A.filter (fun a => b ∈ N a)).card ≤ w) :
    A.card * u ≤ T.card * w := by
  calc
    A.card * u = ∑ _a ∈ A, u := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, ∑ b ∈ T, if b ∈ N a then 1 else 0 := by
      apply sum_le_sum
      intro a ha
      rw [sum_boole, filter_mem_eq_inter, Nat.cast_id]
      exact lo a ha
    _ = ∑ b ∈ T, ∑ a ∈ A, if b ∈ N a then 1 else 0 := sum_comm
    _ ≤ ∑ _b ∈ T, w := by
      apply sum_le_sum
      intro b hb
      rw [sum_boole, Nat.cast_id]
      exact hi b hb
    _ = T.card * w := by rw [sum_const,Nat.nsmul_eq_mul]

/-- At each of five positions in a row of the square suppose the
expansion on another row uses three of five columns. Then some column
has weight at least four in the reverse direction. -/
theorem IsSquare.no_five (hs : IsSquare s) (r q : Fin n) (A B : Finset (Fin n))
    (hA : A.card = 5) (hB : B.card = 5)
    (sub : ∀ a ∈ A, support s (r,a) q ⊆ B)
    (left : ∀ a ∈ A, (support s (r,a) q).card = 3)
    (right : ∀ b ∈ B, (support s (q,b) r).card ≤ 3) : False := by
  let N := fun c => support s (r,c) q
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have size : (N a).card = 3 := left a ha
  have lo (c) (hc : c ∈ A) : 2 ≤ (N a ∩ N c).card := by
    by_cases h : a = c
    · subst c
      rw [inter_self, size]
      decide
    have le := card_le_card (union_subset (sub a ha) (sub c hc))
    have count := card_union_add_card_inter (N a) (N c)
    have ne := hs.inter_ne_one (hs.along_row (x := (r,a)) (y := (r,c))
      (fun he => h (congrArg Prod.snd he)) rfl) q
    change (N a ∩ N c).card ≠ 1 at ne
    change (N a ∪ N c).card ≤ B.card at le
    have size' : (N c).card = 3 := left c hc
    omega
  have hi (b) (hb : b ∈ N a) : (A.filter (fun c => b ∈ N c)).card ≤ 3 := by
    apply le_trans _ (right b (sub a ha hb))
    apply card_le_card
    intro c hc
    have e := mass_ne.mpr (mem_support.mp (mem_filter.mp hc).2)
    rw [mass_symm] at e
    exact mem_support.mpr (mass_ne.mp e)
  have ineq := intersection_bound A N (N a) lo hi
  rw [hA,size] at ineq
  omega

theorem full_seven {v : Family 3 7} (h : IsFamily v) (i : Fin 3)
    (hnc : IsNonclassical (v i)) : (fullRays (v i)).card ≤ 2 := by
  have b := h.full_bound i (multiplicity_seven h i) hnc (h.row_three (by decide) i)
  norm_num at b
  exact_mod_cast (show ((fullRays (v i)).card : ℝ) ≤ 2 by linarith only [b])

theorem full_eight {v : Family 4 8} (h : IsFamily v) (i : Fin 4)
    (hnc : IsNonclassical (v i)) : (fullRays (v i)).card ≤ 0 := by
  have b := h.full_bound i (multiplicity_eight h i) hnc (row_four_eight h i)
  norm_num at b
  exact_mod_cast (show ((fullRays (v i)).card : ℝ) ≤ 0 by linarith only [b])

namespace Nine

variable {v : Family 4 9} (h : IsFamily v) (i : Fin 4)
include h

/-- Four full rays would force equality in the expansion count for
every singleton, on every other row. -/
theorem tight_rows (four : (fullRays (v i)).card = 4) {x : Cell 9}
    (hx : mult (v i) x = 1) {r : Fin 9} (hr : r ≠ x.1) :
    (support (v i) x r).card = 3 := by
  have hw := h.row_three (by decide) i
  have cost := h.full_cost (i := i) (x := x) (by omega)
  rw [four] at cost
  norm_num at cost
  have hi : (needed (v i) x).card ≤ 24 := by
    exact_mod_cast (show ((needed (v i) x).card : ℝ) ≤ 24 by linarith only [cost])
  have lo := needed_lower (h.square i) hw x
  have equal : (∑ _q ∈ missingRows (v i) x, 3) =
      ∑ q ∈ missingRows (v i) x, (support (v i) x q).card := by
    rw [sum_const,Nat.nsmul_eq_mul, (h.square i).missing_card, ← needed_card]
    omega
  have all := (sum_eq_sum_iff_of_le (s := missingRows (v i) x)
    (f := fun _ => 3) (g := fun q => (support (v i) x q).card)
    (fun q hq => hw x q (mem_missingRows.mp hq))).mp equal
  exact (all r (missing_of_single hx hr)).symm

theorem no_four : (fullRays (v i)).card ≠ 4 := by
  intro four
  let A (r : Fin 9) := univ \ fullCols (v i) r
  have card (r : Fin 9) : (A r).card = 5 := by
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),
      ← (h.square i).fullRays_card, four, card_univ, Fintype.card_fin]
  have single {r c : Fin 9} (hc : c ∈ A r) : mult (v i) (r,c) = 1 :=
    (multiplicity_nine h i (r,c)).resolve_right
      (fun he => (mem_sdiff.mp hc).2 (mem_fullCols.mpr he))
  apply (h.square i).no_five 0 1 (A 0) (A 1) (card 0) (card 1)
  · intro c hc d hd
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro he
    have low : mult (v i) (0,c) < 9 := by rw [single hc]; decide
    exact mass_ne.mpr (mem_support.mp hd) ((h.square i).full_zero low (mem_fullCols.mp he))
  · intro c hc
    exact tight_rows h i four (single hc) (by simp)
  · intro d hd
    exact (tight_rows h i four (single hd) (by simp)).le

end Nine

theorem full_nine {v : Family 4 9} (h : IsFamily v) (i : Fin 4)
    (hnc : IsNonclassical (v i)) : (fullRays (v i)).card ≤ 3 := by
  have b := h.full_bound i (multiplicity_nine h i) hnc (h.row_three (by decide) i)
  norm_num at b
  have le : (fullRays (v i)).card ≤ 4 := by
    exact_mod_cast (show ((fullRays (v i)).card : ℝ) ≤ 4 by linarith only [b])
  have ne := Nine.no_four h i
  omega

/-- Proposition p:mult. The first conclusion applies also to classical
outputs. The upper bound on the number of full rays is per nonclassical
output, with no restriction on the other outputs. -/
theorem p_mult {sMax : ℕ} (param :
    (n = 7 ∧ t = 3 ∧ sMax = 2) ∨ (n = 8 ∧ t = 4 ∧ sMax = 0) ∨
    (n = 9 ∧ t = 4 ∧ sMax = 3)) (h : IsFamily v) (i : Fin t) :
    (∀ x, mult (v i) x = 1 ∨ mult (v i) x = n) ∧
    (IsNonclassical (v i) → (fullRays (v i)).card ≤ sMax) := by
  rcases param with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨multiplicity_seven h i, full_seven h i⟩
  · exact ⟨multiplicity_eight h i, full_eight h i⟩
  · exact ⟨multiplicity_nine h i, full_nine h i⟩

/-- The same proposition for any member of a literal set of squares. -/
theorem p_mult_set {sMax : ℕ} (param :
    (n = 7 ∧ t = 3 ∧ sMax = 2) ∨ (n = 8 ∧ t = 4 ∧ sMax = 0) ∨
    (n = 9 ∧ t = 4 ∧ sMax = 3)) {S : Set (Square n)}
    (hcard : S.ncard = t) (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (hm : s ∈ S) :
    (∀ x, mult s x = 1 ∨ mult s x = n) ∧
    (IsNonclassical s → (fullRays s).card ≤ sMax) := by
  obtain ⟨w,i,h,rfl⟩ := family_of_member (by omega : 0 < t) hcard hs hp hm
  exact p_mult param h i

end Nonclassical
