module

public import Nonclassical.SwitchBases
public import Nonclassical.CutGraph

/-!
# Conditional counting and spectrum interfaces for sec:sw

The number of representatives, their tests, and the species bound are
all parameters. The resulting right sides are finite matching problems.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
namespace Incidence
variable {d n t : ℕ} {A A' : Table d n} {s : Square n}

lemma rayCount_permute (s : Square n) (p : Equiv.Perm (Cell n)) :
    rayCount (s ∘ p) = rayCount s := by
  have eq : Set.range (fun z => ray ((s ∘ p) z)) = Set.range (fun z => ray (s z)) := by
    ext r
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨p z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,rfl⟩ := p.surjective z
      exact ⟨w,rfl⟩
  exact congrArg Set.ncard eq

def Admits (A : Table d n) : Prop := ∃ s, Completion A s ∧ ¬ Based s

theorem Relabel.admits (e : Relabel A A') (h : Admits A') : Admits A := by
  obtain ⟨s,h,nb⟩ := h
  exact ⟨_,e.pull h,fun hb => nb (e.based_iff.mp hb)⟩

def Admitting (q : Species d n) : Prop :=
  ∃ I : Input d n, species I = q ∧ Admits I.val

lemma admitting_iff (I : Input d n) : Admitting (species I) ↔ Admits I.val := by
  constructor
  · rintro ⟨J,eq,h⟩
    obtain ⟨e⟩ := (species_eq I J).mp eq.symm
    exact e.admits h
  · exact fun h => ⟨I,rfl,h⟩

/-- Count actual Hilbert-space rays for a distinguished output in families
of order n and size t with every other output classical. -/
theorem family_spectrum (n : ℕ) (i : Fin t) (q : ℕ) :
    (∃ v : Family t n, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧ rayCount (v i) = q) ↔
    ∃ (A : Table (t+1) n) (s : Square n), IsOA A ∧ Completion A s ∧ rayCount s = q := by
  constructor
  · rintro ⟨v,h,others,eq⟩
    obtain ⟨A,oa,hc⟩ := h.array_of_others others
    exact ⟨A,v i,oa,hc,eq⟩
  · rintro ⟨A,s,oa,h,eq⟩
    obtain ⟨v,p,hv,he,other⟩ := h.to_family oa i
    exact ⟨v,hv,other,by rw [he,rayCount_permute,eq]⟩

namespace Eight
variable {k : ℕ} {R : Fin k → Table 4 8}

/-- A description for every representative, with each external input
kept separate from the logical implication. -/
structure Evidence (R : Fin k → Table 4 8) : Prop where
  legal : ∀ i, IsOA (R i)
  different : Function.Injective (fun i => signature (R i))
  bound : Nat.card (Species 4 8) ≤ k
  test : ∀ i, Certified (R i)

namespace Evidence
variable (data : Evidence R)
include data

theorem coverage : Covers R :=
  covers_of_records R data.legal data.different data.bound

theorem sparse {A : Table 4 8} {s : Square 8} (oa : IsOA A) (h : Completion A s) :
    Sparse A s :=
  catalogue_sparse R data.legal data.different data.bound data.test oa h

theorem admits_iff_matching (i : Fin k) : Admits (R i) ↔ HasMatching (R i) 1 :=
  (Eight.admits_iff (data.legal i) (data.test i)).trans matching_one_iff.symm

/-- A bijection of the two relevant subsets, without any evaluation of
their cardinalities or assumption on which representatives work. -/
theorem count :
    Nat.card {q : Species 4 8 // Admitting q} =
      Nat.card {i : Fin k // HasMatching (R i) 1} := by
  let I (i) : Input 4 8 := ⟨R i,data.legal i⟩
  let f (i : {i : Fin k // HasMatching (R i) 1}) : {q : Species 4 8 // Admitting q} :=
    ⟨species (I i.val),(admitting_iff (I i.val)).mpr ((data.admits_iff_matching i.val).mpr i.property)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      have he : species (I a.val) = species (I b.val) := congrArg Subtype.val eq
      obtain ⟨e⟩ := (species_eq _ _).mp he
      exact Subtype.ext (data.different e.signature_eq)
    · rintro ⟨q,J,hq,realizable⟩
      obtain ⟨i,⟨e⟩⟩ := data.coverage J.val J.property
      have hit := (data.admits_iff_matching i).mp (e.admits realizable)
      exact ⟨⟨i,hit⟩,Subtype.ext (((species_eq (I i) J).mpr ⟨e⟩).trans hq)⟩
  exact Nat.card_congr (Equiv.ofBijective f bij).symm

/-- Collect the attainable ray counts across all representatives. -/
theorem spectrum (i : Fin 3) (q : ℕ) :
    (∃ v : Family 3 8, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧ rayCount (v i) = q) ↔
      ∃ (a : Fin k) (j : ℕ), q = 8 + 2*j ∧ HasMatching (R a) j := by
  rw [family_spectrum]
  constructor
  · rintro ⟨A,s,oa,h,rfl⟩
    obtain ⟨a,⟨e⟩⟩ := data.coverage A oa
    exact ⟨a,(Eight.spectrum (data.legal a) (data.test a) _).mp
      ⟨_,e.pull h,rayCount_permute s e.point⟩⟩
  · rintro ⟨a,j,rfl,cert⟩
    obtain ⟨s,h,eq⟩ := cert.realize (0,0)
    exact ⟨R a,s,data.legal a,h,eq⟩

/-- An eligible matching of size four on one input is sufficient for
attainability of all five counts. It is an explicit hypothesis. -/
theorem spectrum_of_four (four : ∃ a, HasMatching (R a) 4) (i : Fin 3) (q : ℕ) :
    (∃ v : Family 3 8, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧ rayCount (v i) = q) ↔
      (q = 8 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 16) := by
  rw [data.spectrum]
  constructor
  · rintro ⟨a,j,eq,L,m,pair,le⟩
    have cap := starts_bound pair.paired
    omega
  · intro choice
    obtain ⟨a,L,m,pair,le⟩ := four
    exact ⟨a,(q-8)/2,by omega,L,m,pair,by omega⟩

end Evidence
end Eight
end Incidence

end Nonclassical
