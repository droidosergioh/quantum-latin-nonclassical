module

public import Nonclassical.OneLine
public import Nonclassical.Reduction

/-!
# The conditional upper bounds of t:small

Turn the simultaneous labels of p:reduce into an array, keeping both
grid coordinates. All rank tests remain explicit hypotheses.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence
variable {n t u p : ℕ} {v : Family t n} {i : Fin t}

/-- Index the other outputs and the two grid coordinates by Fin (t+1). -/
def outsideIndex (i : Fin t) : Fin (t+1) ≃ ↥(competitors i) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (card_competitors i))).symm

def outsideTable (i : Fin t) (L : Fin t → Symbols n) : Table (t+1) n :=
  fun j => gridLabels L (outsideIndex i j).val

theorem LabelsOutside.array {b : Fin t → Basis n} {L : Fin t → Symbols n}
    {a : Fin t → Cell n → ℂ} (e : LabelsOutside v i b L a) (h : IsFamily v) :
    IsOA (outsideTable i L) ∧ Completion (outsideTable i L) (v i) := by
  constructor
  · intro j k ne
    exact e.pair _ (outsideIndex i j).property _ (outsideIndex i k).property
      (fun he => ne ((outsideIndex i).injective (Subtype.ext he)))
  · exact ⟨(h.square i).unit,fun l => e.line_basis h (outsideIndex i l.1).property l.2⟩

/-- For any order, if the other outputs are classical then the specified
output is a completion of an actual orthogonal array with t+1 coordinates. -/
theorem IsFamily.array_of_others (h : IsFamily v)
    (others : ∀ j, j ≠ i → IsClassical (v j)) :
    ∃ A : Table (t+1) n, IsOA A ∧ Completion A (v i) := by
  obtain ⟨_,L,_,e⟩ := h.labels_outside others
  exact ⟨outsideTable i L,e.array h⟩

/-- One-line reduction at arbitrary order, with at most one possible
nonclassical output specified in advance. -/
theorem IsFamily.classical_of_rank [Fact p.Prime] (h : IsFamily v)
    (others : ∀ j, j ≠ i → IsClassical (v j)) (test : RankTest p (t+1) n) :
    IsClassical (v i) := by
  obtain ⟨A,oa,hc⟩ := h.array_of_others others
  exact (test A oa).classical hc (h.square i)

/-- The three exact sizes. In particular the labels are simultaneous
and are ordinary orthogonal Latin squares for all pairs. -/
theorem rank_reduction [Fact p.Prime]
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) (test : RankTest p (t+1) n) : HasClassicalLabels v := by
  apply h.classical_labels_iff.mpr
  intro i
  by_contra hn
  have nc := not_not.mp (mt (classical_iff (h.square i)).mpr hn)
  exact hn (h.classical_of_rank (others_classical param h nc) test)

/-- Any counterexample would supply a *single* orthogonal array where
every line has a distinct pair failing the modular rank test both ways. -/
theorem rank_obstruction [Fact p.Prime]
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : IsFamily v) (nc : IsNonclassical (v i)) :
    ∃ A : Table (t+1) n, IsOA A ∧ Completion A (v i) ∧
      ∀ l, ∃ x ∈ line A l, ∃ y ∈ line A l, x ≠ y ∧
        ¬ FullRank (ZMod p) A x y ∧ ¬ FullRank (ZMod p) A y x := by
  obtain ⟨A,oa,c⟩ := h.array_of_others (others_classical param h nc)
  have failure : ¬ Pass p A :=
    fun ht => (classical_iff (h.square i)).mp (ht.classical c (h.square i)) nc
  unfold Pass OnLine at failure
  push Not at failure
  exact ⟨A,oa,c,failure⟩

/-- Restrict to any positive size while keeping the chosen output. -/
theorem IsFamily.retaining {w : Family u n} (h : IsFamily w)
    (ht : 0 < t) (le : t ≤ u) (k : Fin u) :
    ∃ (v : Family t n) (i : Fin t), IsFamily v ∧ v i = w k := by
  let i : Fin t := ⟨0,ht⟩
  let e (j : Fin t) := Equiv.swap (Fin.castLE le i) k (Fin.castLE le j)
  have inj : Function.Injective e := by
    intro a b hab
    have eq := (Equiv.swap (Fin.castLE le i) k).injective hab
    exact Fin.ext (congrArg (@Fin.val u) eq)
  refine ⟨fun j => w (e j),i,⟨fun j => h.square _,fun a b ne =>
    h.pair _ _ (fun eq => ne (inj eq))⟩,?_⟩
  simp [e]

/-- The upper-bound argument of t:small, with its finite test exposed.
Here t is the threshold size, and u is the actual size. -/
theorem rank_reduction_ge {w : Family u n} [Fact p.Prime]
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (le : t ≤ u) (h : IsFamily w) (test : RankTest p (t+1) n) :
    HasClassicalLabels w := by
  apply h.classical_labels_iff.mpr
  intro k
  obtain ⟨v,i,hv,he⟩ := h.retaining (t := t) (by omega) le k
  rw [← he]
  exact hv.classical_labels_iff.mp (rank_reduction param hv test) i

/-- The same conditional reduction for a set of pairwise orthogonal squares. -/
theorem rank_reduction_set [Fact p.Prime] {S : Set (Square n)}
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (le : t ≤ S.ncard) (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (test : RankTest p (t+1) n) : ∀ a ∈ S, IsClassical a := by
  intro a ha
  obtain ⟨w,i,h,rfl⟩ := family_of_member (t := S.ncard) (by omega) rfl hs hp ha
  exact h.classical_labels_iff.mp (rank_reduction_ge param le h test) i

/-- Exactly the three mod-five hypotheses used in the paper. -/
theorem small_of_three_tests {w : Family u n}
    (seven : RankTest 5 4 7) (eight : RankTest 5 5 8) (nine : RankTest 5 5 9)
    (sizes : (n = 7 ∧ 3 ≤ u) ∨ (n = 8 ∧ 4 ≤ u) ∨ (n = 9 ∧ 4 ≤ u))
    (h : IsFamily w) : HasClassicalLabels w := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases sizes with ⟨rfl,le⟩ | ⟨rfl,le⟩ | ⟨rfl,le⟩
  · exact rank_reduction_ge (by omega) le h seven
  · exact rank_reduction_ge (by omega) le h eight
  · exact rank_reduction_ge (by omega) le h nine

end Nonclassical
