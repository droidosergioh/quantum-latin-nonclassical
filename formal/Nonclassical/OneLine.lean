module

public import Nonclassical.LineSupport
public import Nonclassical.ModularLift

/-!
# Single-line tests

The line can depend on the input array. A pair may be supplied in either
order, so a certificate only needs one test per unordered pair.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n p : ℕ} {A : Table d n} {s : Square n} {x y z : Cell n} {l : Line d n}

def FullRank (K : Type*) [Ring K] (A : Table d n) (x y : Cell n) : Prop :=
  Function.Injective (over K A x y).mulVec

/-- A predicate on unordered distinct pairs of points of a specified line. -/
def OnLine (A : Table d n) (l : Line d n) (P : Cell n → Cell n → Prop) : Prop :=
  ∀ x ∈ line A l, ∀ y ∈ line A l, x ≠ y → P x y ∨ P y x

/-- One successful line at modulus p for this input. -/
def Pass (p : ℕ) (A : Table d n) : Prop :=
  ∃ l, OnLine A l (FullRank (ZMod p) A)

/-- A finite sufficient condition, stated without a catalogue. -/
def RankTest (p d n : ℕ) : Prop := ∀ A : Table d n, IsOA A → Pass p A

theorem FullRank.complex [Fact p.Prime] (test : FullRank (ZMod p) A x y) :
    FullRank ℂ A x y :=
  complex_injective_of_mod (incidence A x y) (p := p) test

lemma FullRank.vanish (test : FullRank ℂ A x y) (h : Completion A s)
    (c : Collinear A x y) (z : Cell n) : crossTerm s x y z = 0 := by
  obtain ⟨off,ker⟩ := l_inc h c
  by_cases hz : z ∈ B A x y
  · have eq : (fun w : ↥(B A x y) => crossTerm s x y w.val) = 0 :=
      test (ker.trans (Matrix.mulVec_zero _).symm)
    exact congrFun eq ⟨z,hz⟩
  · exact off z hz

lemma FullRank.forbidden (test : FullRank ℂ A x y) (h : Completion A s)
    (hx : x ∈ components A s z l) (hy : y ∈ components A s z l) (ne : x ≠ y) : False :=
  cross_of_components hx hy (test.vanish h (collinear_of_components hx hy ne) z)

/-- The rigidity conclusion of l:inc. The test only involves one line,
and each matrix used in the test still has every line as a row. -/
theorem l_inc_based (h : Completion A s) (test : OnLine A l (FullRank ℂ A)) : Based s := by
  apply h.based_of_sparse (l := l)
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  rcases test x (mem_components.mp hx).1 y (mem_components.mp hy).1 ne with hxy | hyx
  · exact hxy.forbidden h hx hy ne
  · exact hyx.forbidden h hy hx (Ne.symm ne)

theorem Pass.based [Fact p.Prime] (test : Pass p A) (h : Completion A s) : Based s := by
  obtain ⟨l,hl⟩ := test
  apply l_inc_based h (l := l)
  intro x hx y hy ne
  exact (hl x hx y hy ne).imp FullRank.complex FullRank.complex

/-- The special case used on the original cell grid. -/
theorem Pass.classical [Fact p.Prime] (test : Pass p A) (h : Completion A s)
    (hs : IsSquare s) : IsClassical s :=
  (based_iff_classical hs).mp (test.based h)

/-- Logical decidability of the literal finite condition. No enumeration
is performed here. -/
def rankTestDecidable (p d n : ℕ) [NeZero p] : Decidable (RankTest p d n) := by
  letI dOA (A : Table d n) : Decidable (IsOA A) := by
    unfold IsOA Function.Bijective
    infer_instance
  letI dPair (A : Table d n) (x y : Cell n) : Decidable (FullRank (ZMod p) A x y) :=
    Fintype.decidableInjectiveFintype _
  letI dLine (A : Table d n) (l : Line d n) :
      Decidable (OnLine A l (FullRank (ZMod p) A)) := by
    unfold OnLine
    infer_instance
  letI dPass (A : Table d n) : Decidable (Pass p A) := by unfold Pass; infer_instance
  unfold RankTest
  infer_instance

end Nonclassical.Incidence
