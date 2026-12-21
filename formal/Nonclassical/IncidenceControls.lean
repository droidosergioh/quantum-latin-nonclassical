import Nonclassical.CatalogueReduction
import Nonclassical.EightWitness

/-!
Boundary checks for the tests in sec:rank and sec:sw. The example uses
four coordinates at order eight. The family upper bound at that order
uses five coordinates.
-/

open Nonclassical Nonclassical.Incidence Finset

namespace Nonclassical.Checks

/-- At d = n the common column set is empty for every collinear pair. -/
theorem empty_columns_check {n p : ℕ} (hn : 2 ≤ n) : RankTest p n n := by
  intro A oa
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨(i,i),?_⟩
  intro x hx y hy ne
  have empty : B A x y = ∅ := card_eq_zero.mp (by
    rw [oa.sizeB hn (collinear hx hy ne)]
    simp)
  left
  intro f g _
  funext z
  exact False.elim (notMem_empty z.val (empty ▸ z.property))

/-- The extra order-eight case cannot satisfy a one-line full-rank
test for any prime. The failing pair can be chosen before the prime. -/
theorem obstruction_check (l : Line 4 8) :
    ∃ x ∈ line Eight.Example.array l, ∃ y ∈ line Eight.Example.array l, x ≠ y ∧
      (∃ z, Possible ℂ Eight.Example.array z x y) ∧
      ∀ p : ℕ, Nat.Prime p →
        ¬ FullRank (ZMod p) Eight.Example.array x y ∧
        ¬ FullRank (ZMod p) Eight.Example.array y x := by
  obtain ⟨s,h,eq⟩ := Eight.Example.completion 1 (by decide)
  have nb := (h.nonclassical_iff l).mpr (by omega)
  have many : ∃ z, 1 < (components Eight.Example.array s z l).card := by
    by_contra! no
    exact nb (h.based_of_sparse no)
  obtain ⟨z,hz⟩ := many
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hz
  refine ⟨x,(mem_components.mp hx).1,y,(mem_components.mp hy).1,ne,
    ⟨z,possible_of_components h hx hy ne⟩,?_⟩
  intro p prime
  have : Fact (Nat.Prime p) := ⟨prime⟩
  exact ⟨fun test => test.complex.forbidden h hx hy ne,
    fun test => test.complex.forbidden h hy hx ne.symm⟩

theorem not_rank_test_check (p : ℕ) (hp : Nat.Prime p) : ¬ RankTest p 4 8 := by
  intro claim
  obtain ⟨l,hl⟩ := claim _ Eight.Example.oa
  obtain ⟨x,hx,y,hy,ne,_,fails⟩ := obstruction_check l
  exact (hl x hx y hy ne).elim (fails p hp).1 (fails p hp).2

theorem survives_modular_pruning_check :
    core Eight.Example.array (PreservesRank (ZMod 10000019) Eight.Example.array) ≠ ∅ := by
  obtain ⟨s,h,eq⟩ := Eight.Example.completion 1 (by decide)
  have nb := (h.nonclassical_iff (0,0)).mpr (by omega)
  rw [← Eight.same_core Eight.Example.oa]
  exact fun empty => nb (based_of_empty h (possible_sound _) empty (0,0))

#print axioms Nonclassical.Checks.empty_columns_check
#print axioms Nonclassical.Checks.obstruction_check
#print axioms Nonclassical.Checks.not_rank_test_check
#print axioms Nonclassical.Checks.survives_modular_pruning_check

end Nonclassical.Checks
