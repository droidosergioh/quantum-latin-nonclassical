module

public import Nonclassical.PlanOfSparse
public import Nonclassical.TransversalCuts
public import Nonclassical.SwitchVectors
public import Nonclassical.SparseCertificates

/-!
# Reduction of the sparse completion problem to finite matching

A pairing encodes disjoint edges on the transversal classes, not an
enumeration. A completion with n + 2j rays exists if and only if a
partition has at least j disjoint eligible pairs. The implication from
a pairing to existence has no sparsity assumption.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n j : ℕ} {A : Table d n} {s : Square n} {L : Symbols n} {m : Fin n → Fin n}

lemma Based.count_le (hb : Based s) : rayCount s ≤ n := by
  obtain ⟨B,h⟩ := hb
  have sub : Set.range (fun z => ray (s z)) ⊆ Set.range (fun i => ray (B i)) := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨i,hi⟩ := h z
    exact ⟨i,hi.symm⟩
  apply (Set.ncard_le_ncard sub).trans
  rw [← Set.image_univ]
  exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ,Nat.card_fin])

/-- Nonclassicality of a completion in terms of actual ray count. -/
theorem Completion.nonclassical_iff (h : Completion A s) (l : Line d n) :
    ¬ Based s ↔ n < rayCount s := by
  obtain ⟨B,hB⟩ := h.basis l
  let e := Fintype.equivFinOfCardEq (h.fiber_card l)
  let b := B.reindex e
  have sub : Set.range (fun i => ray (b i)) ⊆ Set.range (fun z => ray (s z)) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(e.symm i).val,?_⟩
    simp [b,OrthonormalBasis.reindex_apply,hB]
  have inj : Function.Injective (fun i => ray (b i)) :=
    fun {i j} he => (Change.ray_iff b.orthonormal i j).mp he
  constructor
  · intro hn
    by_contra! le
    have eq := Set.eq_of_subset_of_ncard_le sub
      (by rw [Set.ncard_range_of_injective inj,Nat.card_fin]; exact le)
    apply hn
    refine ⟨b,fun z => ?_⟩
    have mem : ray (s z) ∈ Set.range (fun i => ray (b i)) := by
      rw [eq]
      exact Set.mem_range_self _
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,hi.symm⟩
  · exact fun gt hb => (not_le_of_gt gt) hb.count_le

/-- All tests in this predicate are on finite sets. -/
def HasMatching (A : Table d n) (j : ℕ) : Prop :=
  ∃ (L : Symbols n) (m : Fin n → Fin n), Pairing A L m ∧ j ≤ (starts m).card

theorem HasMatching.realize (cert : HasMatching A j) (l : Line d n) :
    ∃ s, Completion A s ∧ rayCount s = n + 2*j := by
  obtain ⟨L,m,pair,le⟩ := cert
  obtain ⟨f,pair',size⟩ := pair.trim le
  obtain ⟨b,plan⟩ := pair'.plan l
  obtain ⟨h,count⟩ := plan.realize (EuclideanSpace.basisFun (Fin n) ℂ)
  exact ⟨_,h,by rw [count,size]⟩

theorem matching_one_iff :
    HasMatching A 1 ↔ ∃ (L : Symbols n), Transversals A L ∧
      ∃ i j, i ≠ j ∧ Separated A L i j := by
  constructor
  · rintro ⟨L,m,pair,pos⟩
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have lt := mem_starts.mp hi
    exact ⟨L,pair.latin,i,m i,lt.ne,pair.eligible i lt.ne'⟩
  · rintro ⟨L,latin,i,j,ne,sep⟩
    let m : Fin n → Fin n := Equiv.swap i j
    have invol : Function.Involutive m := Equiv.swap_apply_self _ _
    have pairs : Pairing A L m := by
      refine ⟨latin,invol,?_⟩
      intro k moved
      by_cases ki : k = i
      · rw [ki,show m i = j from Equiv.swap_apply_left i j]
        exact sep
      by_cases kj : k = j
      · rw [kj,show m j = i from Equiv.swap_apply_right i j]
        exact sep.symm
      exact (moved (Equiv.swap_apply_of_ne_of_ne ki kj)).elim
    have pos := card_pos.mpr (show (moved m).Nonempty from
      ⟨i,mem_moved.mpr ((Equiv.swap_apply_left i j).trans_ne ne.symm)⟩)
    rw [moved_card invol] at pos
    exact ⟨L,m,pairs,by omega⟩

/-- A structural description relative to any chosen reference basis,
together with the exact number of rays. -/
theorem sparse_structure (oa : IsOA A) (nd : n ≤ 2*d) (h : Completion A s)
    (sp : Sparse A s) (l : Line d n) :
    ∃ L m b, IsPlan A L m b ∧ Uses A s l L m b ∧ Encodes s L b ∧
      rayCount s = n + 2 * (starts m).card ∧ 2 * (starts m).card ≤ n := by
  obtain ⟨L,m,b,plan,code,uses⟩ := plan_of_sparse oa nd h sp l
  exact ⟨L,m,b,plan,uses,code,plan.ray_count code,starts_bound plan.paired⟩

theorem spectrum_iff (oa : IsOA A) (nd : n ≤ 2*d) (l : Line d n)
    (sp : ∀ s, Completion A s → Sparse A s) (q : ℕ) :
    (∃ s, Completion A s ∧ rayCount s = q) ↔
      ∃ j, q = n + 2*j ∧ HasMatching A j := by
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨L,m,_,plan,_,_,count,_⟩ := sparse_structure oa nd h (sp s h) l
    exact ⟨_,count,L,m,plan.pairing,le_rfl⟩
  · rintro ⟨j,rfl,test⟩
    exact test.realize l

theorem nonclassical_iff_cut (oa : IsOA A) (nd : n ≤ 2*d) (l : Line d n)
    (sp : ∀ s, Completion A s → Sparse A s) :
    (∃ s, Completion A s ∧ ¬ Based s) ↔
      ∃ (L : Symbols n), Transversals A L ∧ ∃ i j, i ≠ j ∧ Separated A L i j := by
  rw [← matching_one_iff]
  constructor
  · rintro ⟨s,h,nb⟩
    obtain ⟨L,m,_,plan,_,_,count,_⟩ := sparse_structure oa nd h (sp s h) l
    have lt := (h.nonclassical_iff l).mp nb
    exact ⟨L,m,plan.pairing,by omega⟩
  · intro test
    obtain ⟨s,h,count⟩ := test.realize l
    exact ⟨s,h,(h.nonclassical_iff l).mpr (by omega)⟩

namespace Eight
variable {A : Table 4 8} {s : Square 8}

/-- A necessary restriction on ray counts for any certified input.
No assertion is made that any particular input meets the certificate. -/
theorem counts (oa : IsOA A) (test : Certified A) (h : Completion A s) :
    rayCount s = 8 ∨ rayCount s = 10 ∨ rayCount s = 12 ∨
    rayCount s = 14 ∨ rayCount s = 16 := by
  obtain ⟨_,_,_,_,_,_,count,bound⟩ :=
    sparse_structure oa (by decide) h (test.sparse oa h) (0,0)
  omega

theorem spectrum (oa : IsOA A) (test : Certified A) (q : ℕ) :
    (∃ s, Completion A s ∧ rayCount s = q) ↔
      ∃ j, q = 8 + 2*j ∧ HasMatching A j :=
  spectrum_iff oa (by decide) (0,0) (fun _ => test.sparse oa) q

theorem admits_iff (oa : IsOA A) (test : Certified A) :
    (∃ s, Completion A s ∧ ¬ Based s) ↔
      ∃ (L : Symbols 8), Transversals A L ∧ ∃ i j, i ≠ j ∧ Separated A L i j :=
  nonclassical_iff_cut oa (by decide) (0,0) (fun _ => test.sparse oa)

end Eight

end Nonclassical.Incidence
