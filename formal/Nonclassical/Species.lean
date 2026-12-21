module

public import Nonclassical.ArrayTransport

/-!
# Coverage by species

The count of species is a parameter. A list of legal and inequivalent
inputs meeting an external upper bound on this count is sufficient.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
variable {d n p k : ℕ}

abbrev Input (d n : ℕ) := {A : Table d n // IsOA A}

def speciesSetoid (d n : ℕ) : Setoid (Input d n) where
  r A A' := Nonempty (Relabel A.val A'.val)
  iseqv := {
    refl := fun A => ⟨Relabel.refl A.val⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

abbrev Species (d n : ℕ) := Quotient (speciesSetoid d n)

def species (A : Input d n) : Species d n := Quotient.mk _ A

theorem species_eq (A A' : Input d n) :
    species A = species A' ↔ Nonempty (Relabel A.val A'.val) :=
  ⟨Quotient.exact,@Quotient.sound _ (speciesSetoid d n) A A'⟩

theorem finite_species (d n : ℕ) : Finite (Species d n) :=
  Finite.of_surjective (species (d := d) (n := n)) Quotient.mk_surjective

def Covers (R : Fin k → Table d n) : Prop :=
  ∀ A : Table d n, IsOA A → ∃ i, Nonempty (Relabel (R i) A)

/-- A sufficient coverage test. The bound is deliberately an assumption. -/
theorem covers_of_count (R : Fin k → Table d n) (legal : ∀ i, IsOA (R i))
    (distinct : ∀ i j, Nonempty (Relabel (R i) (R j)) → i = j)
    (bound : Nat.card (Species d n) ≤ k) : Covers R := by
  have : Finite (Species d n) := finite_species d n
  let f (i : Fin k) := species (d := d) (n := n) ⟨R i,legal i⟩
  have inj : Function.Injective f :=
    fun {i j} he => distinct i j ((species_eq ⟨R i,legal i⟩ ⟨R j,legal j⟩).mp he)
  have size := Nat.card_le_card_of_injective f inj
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm size (by rw [Nat.card_fin]; exact bound)⟩).surjective
  intro A h
  obtain ⟨i,hi⟩ := surj (species ⟨A,h⟩)
  exact ⟨i,(species_eq ⟨R i,legal i⟩ ⟨A,h⟩).mp hi⟩

theorem Covers.rankTest {R : Fin k → Table d n} (coverage : Covers R)
    (tests : ∀ i, Pass p (R i)) : RankTest p d n := by
  intro A oa
  obtain ⟨i,⟨e⟩⟩ := coverage A oa
  exact e.pass (tests i)

/-- The normalized line can be fixed across representatives. -/
theorem Covers.fixed_line {R : Fin k → Table d n} (coverage : Covers R) (l : Line d n)
    (tests : ∀ i, OnLine (R i) l (FullRank (ZMod p) (R i))) : RankTest p d n :=
  coverage.rankTest (fun i => ⟨l,tests i⟩)

end Nonclassical.Incidence
