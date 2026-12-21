module

public import Nonclassical.SwitchPlan

/-!
# Matchings of disconnected pairs of transversals

Disconnectivity is given by an explicit nontrivial cut with no collinear
edge across it. Independent cuts on disjoint pairs combine into one plan.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {L : Symbols n} {m : Fin n → Fin n} {b : Cell n → Bool}
    {i j : Fin n} {S : Finset (Cell n)}

def InPair (L : Symbols n) (i j : Fin n) (z : Cell n) : Prop := L z = i ∨ L z = j

/-- Only the intersection of S with the two classes is relevant. -/
structure Cut (A : Table d n) (L : Symbols n) (i j : Fin n) (S : Finset (Cell n)) :
    Prop where
  left : ∃ z, InPair L i j z ∧ z ∈ S
  right : ∃ z, InPair L i j z ∧ z ∉ S
  closed : ∀ z w, Collinear A z w → InPair L i j z → InPair L i j w → (z ∈ S ↔ w ∈ S)

def Separated (A : Table d n) (L : Symbols n) (i j : Fin n) : Prop := ∃ S, Cut A L i j S

/-- A matching in the graph on transversal classes. Fixed labels are
unused vertices, and each two-cycle must be an eligible edge. -/
structure Pairing (A : Table d n) (L : Symbols n) (m : Fin n → Fin n) : Prop where
  latin : Transversals A L
  paired : Function.Involutive m
  eligible : ∀ i, m i ≠ i → Separated A L i (m i)

lemma Transversals.distinct (latin : Transversals A L) {z w : Cell n}
    (c : Collinear A z w) : L z ≠ L w := by
  obtain ⟨ne,j,he⟩ := c
  intro eq
  have e := (latin (j,A j w)).injective
    (a₁ := ⟨z,he⟩) (a₂ := ⟨w,rfl⟩) eq
  exact ne (congrArg Subtype.val e)

lemma Separated.symm (h : Separated A L i j) : Separated A L j i := by
  obtain ⟨S,cut⟩ := h
  obtain ⟨x,hx,xs⟩ := cut.left
  obtain ⟨y,hy,ys⟩ := cut.right
  exact ⟨S,⟨x,hx.symm,xs⟩,⟨y,hy.symm,ys⟩,
    fun z w c hz hw => cut.closed z w c hz.symm hw.symm⟩

lemma Cut.visits (cut : Cut A L i j S) (latin : Transversals A L)
    (a : Fin d) (k : Fin n) (hk : k = i ∨ k = j) :
    (∃ z, L z = k ∧ z ∈ S) ∧ ∃ z, L z = k ∧ z ∉ S := by
  have transfer (z) (hz : InPair L i j z) :
      ∃ w, L w = k ∧ (z ∈ S ↔ w ∈ S) := by
    obtain ⟨w,hw⟩ := (latin (a,A a z)).surjective k
    have eq : L w.val = k := hw
    refine ⟨w.val,eq,?_⟩
    by_cases ne : z = w.val
    · exact iff_of_eq (congrArg (fun t => t ∈ S) ne)
    · exact cut.closed z w.val ⟨ne,a,w.property.symm⟩ hz
        (by unfold InPair; rw [eq]; exact hk)
  obtain ⟨z,hz,zs⟩ := cut.left
  obtain ⟨w,hw,ws⟩ := cut.right
  obtain ⟨x,hx,xe⟩ := transfer z hz
  obtain ⟨y,hy,ye⟩ := transfer w hw
  exact ⟨⟨x,hx,xe.mp zs⟩,⟨y,hy,mt ye.mpr ws⟩⟩

theorem IsPlan.pairing (plan : IsPlan A L m b) : Pairing A L m := by
  refine ⟨plan.latin,plan.paired,?_⟩
  intro i ne
  obtain ⟨z,hz,bz⟩ := (plan.used i).mp ne
  obtain ⟨w,hw,bw⟩ := plan.base i
  refine ⟨univ.filter (fun x => b x = true),⟨z,Or.inl hz,by simp [bz]⟩,
    ⟨w,Or.inl hw,by simp [bw]⟩,?_⟩
  intro x y c hx hy
  have eq : m (L x) = L y := by
    have diff := plan.distinct c
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (diff (hx.trans hy.symm)).elim
    · rw [hx,hy]
    · rw [hx,hy,plan.paired i]
    · exact (diff (hx.trans hy.symm)).elim
  simp [plan.cut _ _ c eq]

namespace Pairing
variable (pair : Pairing A L m)
include pair

lemma orbit (i : Fin n) :
    let a := min i (m i)
    (a = i ∧ m a = m i) ∨ (a = m i ∧ m a = i) := by
  dsimp
  rcases le_total i (m i) with le | le
  · exact Or.inl (by simp [min_eq_left le])
  · exact Or.inr (by simp [min_eq_right le,pair.paired i])

theorem plan (l : Line d n) : ∃ b, IsPlan A L m b := by
  classical
  have chooseCut (i : Fin n) : ∃ S, m i ≠ i → Cut A L i (m i) S := by
    by_cases ne : m i ≠ i
    · obtain ⟨S,cut⟩ := pair.eligible i ne
      exact ⟨S,fun _ => cut⟩
    · exact ⟨∅,fun diff => (ne diff).elim⟩
  choose D hD using chooseCut
  let a (i) := min i (m i)
  let b (z) := decide (m (L z) ≠ L z ∧ z ∈ D (a (L z)))
  have cut (i) (ne : m i ≠ i) : Cut A L (a i) (m (a i)) (D (a i)) := by
    apply hD
    rcases pair.orbit i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact fun eq => ne (h₂.symm.trans (eq.trans h₁))
    · exact fun eq => ne (h₁.symm.trans (eq.symm.trans h₂))
  have mem (i) : i = a i ∨ i = m (a i) := by
    rcases pair.orbit i with ⟨h₁,_⟩ | ⟨_,h₂⟩
    · exact Or.inl h₁.symm
    · exact Or.inr h₂.symm
  have mem' (i) : m i = a i ∨ m i = m (a i) := by
    rcases pair.orbit i with ⟨_,h₂⟩ | ⟨h₁,_⟩
    · exact Or.inr h₂.symm
    · exact Or.inl h₁.symm
  refine ⟨b,pair.latin,pair.paired,?_,?_,?_⟩
  · intro i
    by_cases ne : m i ≠ i
    · obtain ⟨z,hz,off⟩ := ((cut i ne).visits pair.latin l.1 i (mem i)).2
      exact ⟨z,hz,by simp [b,hz,off]⟩
    · obtain ⟨z,hz⟩ := (pair.latin l).surjective i
      have eq : L z.val = i := hz
      exact ⟨z.val,eq,by simp [b,eq,ne]⟩
  · intro i
    constructor
    · intro ne
      obtain ⟨z,hz,on⟩ := ((cut i ne).visits pair.latin l.1 i (mem i)).1
      exact ⟨z,hz,by simp [b,hz,ne,on]⟩
    · rintro ⟨z,rfl,on⟩
      exact (of_decide_eq_true on).1
  · intro z w col eq
    have diff := pair.latin.distinct col
    have ne : m (L z) ≠ L z := eq.trans_ne diff.symm
    have ne' : m (L w) ≠ L w := by rw [← eq,pair.paired]; exact ne.symm
    have same : a (L w) = a (L z) := by
      unfold a
      rw [← eq,pair.paired,min_comm]
    have cc := (cut _ ne).closed z w col (mem _) (by
      unfold InPair
      rw [← eq]
      exact mem' _)
    simp [b,ne,ne',same,cc]

/-- Any submatching is again valid. -/
theorem restrict (U : Finset (Fin n)) (sub : U ⊆ starts m) :
    ∃ m', Pairing A L m' ∧ starts m' = U := by
  let f (i) := if min i (m i) ∈ U then m i else i
  have invol : Function.Involutive f := by
    intro i
    by_cases h : min i (m i) ∈ U
    · have eq : f i = m i := by simp [f,h]
      rw [eq]
      simp only [f,pair.paired i,min_comm (m i) i,ite_eq_left h]
    · simp [f,h]
  refine ⟨f,⟨pair.latin,invol,?_⟩,?_⟩
  · intro i diff
    unfold f at diff ⊢
    split at diff
    · rename_i h
      rw [ite_eq_left h]
      exact pair.eligible i diff
    · exact (diff rfl).elim
  · ext i
    rw [mem_starts]
    constructor
    · intro lt
      unfold f at lt
      split at lt
      · rename_i h
        rwa [min_eq_left lt.le] at h
      · exact (lt_irrefl _ lt).elim
    · intro hi
      have lt := mem_starts.mp (sub hi)
      simp [f,min_eq_left lt.le,hi,lt]

theorem trim {j : ℕ} (hj : j ≤ (starts m).card) :
    ∃ m', Pairing A L m' ∧ (starts m').card = j := by
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq hj
  obtain ⟨m',valid,eq⟩ := pair.restrict _ sub
  exact ⟨m',valid,by rw [eq,card]⟩

end Pairing

end Nonclassical.Incidence
