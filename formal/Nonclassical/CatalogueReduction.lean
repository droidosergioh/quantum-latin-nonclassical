module

public import Nonclassical.CompletionGrid
public import Nonclassical.SpeciesRecords
public import Nonclassical.RankMinors

/-! # The finite interface of the single-line reduction -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Incidence

namespace Incidence
variable {d n p k : ℕ} {A : Table d n} {x y : Cell n}

/-- A directly checkable modular witness for one ordered pair. -/
theorem fullRank_iff_left_inverse [Fact p.Prime] :
    FullRank (ZMod p) A x y ↔
      ∃ L : Matrix ↥(B A x y) (Line d n) (ZMod p), L * over (ZMod p) A x y = 1 :=
  injective_iff_left_inverse _

/-- A pivot row certificate that only needs the original integer matrix. -/
def PivotRows (p : ℕ) (A : Table d n) (x y : Cell n) : Prop :=
  ∃ r : ↥(B A x y) ↪ Line d n, ¬ (p : ℤ) ∣ ((incidence A x y).submatrix r id).det

theorem fullRank_iff_pivots [Fact p.Prime] :
    FullRank (ZMod p) A x y ↔ PivotRows p A x y :=
  injective_mod_iff_minor (incidence A x y)

theorem pass_iff_pivots [Fact p.Prime] :
    Pass p A ↔ ∃ l, OnLine A l (PivotRows p A) := by
  simp only [Pass,OnLine,fullRank_iff_pivots]

/-- Each pair may be listed just once. The successful orientation need
not be the same as a chosen ordering of the points. -/
theorem pass_of_pairs (l : Line d n) (pairs : Finset (Cell n × Cell n))
    (cover : ∀ x ∈ line A l, ∀ y ∈ line A l, x ≠ y → (x,y) ∈ pairs ∨ (y,x) ∈ pairs)
    (test : ∀ q ∈ pairs, FullRank (ZMod p) A q.1 q.2) : Pass p A :=
  ⟨l,fun x hx y hy ne => (cover x hx y hy ne).imp (test (x,y)) (test (y,x))⟩

/-- A list of inputs together with the finite tests from sec:rank.
The species bound is intentionally separate. -/
structure Catalogue (p : ℕ) (R : Fin k → Table d n) (l : Line d n) : Prop where
  legal : ∀ i, IsOA (R i)
  different : Function.Injective (fun i => signature (R i))
  tests : ∀ i, OnLine (R i) l (FullRank (ZMod p) (R i))

theorem Catalogue.rankTest {R : Fin k → Table d n} {l : Line d n}
    (h : Catalogue p R l) (bound : Nat.card (Species d n) ≤ k) : RankTest p d n :=
  rankTest_of_records R h.legal h.different bound l h.tests

end Incidence

/-- A direct application of the conditional reduction with the external
species bound and the three finite per-catalogue requirements separated. -/
theorem catalogue_reduction {n t u k p : ℕ} [Fact p.Prime] {v : Family u n}
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (le : t ≤ u) (h : IsFamily v)
    (R : Fin k → Table (t+1) n) (l : Line (t+1) n)
    (bound : Nat.card (Species (t+1) n) ≤ k)
    (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (tests : ∀ i, OnLine (R i) l (FullRank (ZMod p) (R i))) :
    HasClassicalLabels v :=
  rank_reduction_ge param le h (rankTest_of_records R legal different bound l tests)

end Nonclassical
