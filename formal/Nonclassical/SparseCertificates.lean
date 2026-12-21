module

public import Nonclassical.LineBlocks
public import Nonclassical.IncidenceMinors
public import Nonclassical.CatalogueReduction

/-!
# Two alternative finite certificates for sparsity in sec:sw

The shortcut tests only pairs on one line. The pruning test examines
the final graphs. The alternatives may be chosen separately for each
input. No evaluation of these assumptions is included.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
namespace Incidence
variable {d n : ℕ} {A : Table d n} {s : Square n} {l : Line d n} {x y : Cell n}

/-- Neither modulus certifies the pair, in either orientation. -/
def Unresolved (A : Table d n) (x y : Cell n) : Prop :=
  ¬ (FullRank (ZMod 2) A x y ∨ FullRank (ZMod 5) A x y ∨
    FullRank (ZMod 2) A y x ∨ FullRank (ZMod 5) A y x)

def Shortcut (A : Table d n) (l : Line d n) : Prop :=
  ∀ x ∈ line A l, ∀ y ∈ line A l, ∀ u ∈ line A l, x ≠ y → x ≠ u →
    Unresolved A x y → Unresolved A x u → y = u

lemma Mates.unresolved (pair : Mates A s l x y) (h : Completion A s) : Unresolved A x y := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ne,z,hx,hy⟩ := pair
  rintro (a | a | a | a)
  · exact a.complex.forbidden h hx hy ne
  · exact a.complex.forbidden h hx hy ne
  · exact a.complex.forbidden h hy hx ne.symm
  · exact a.complex.forbidden h hy hx ne.symm

theorem Shortcut.matching (test : Shortcut A l) (h : Completion A s) : Matching A s l :=
  fun x y u xy xu => test x xy.on_line.1 y xy.on_line.2 u xu.on_line.2 xy.1 xu.1
    (xy.unresolved h) (xu.unresolved h)

theorem Shortcut.sparse (test : Shortcut A l) (h : Completion A s) : Sparse A s :=
  (test.matching h).sparse h

namespace Eight

def Pruned (A : Table 4 8) : Prop :=
  TriangleFree A (PreservesRank (ZMod 10000019) A) (core A (PreservesRank (ZMod 10000019) A))

def Certified (A : Table 4 8) : Prop := (∃ l, Shortcut A l) ∨ Pruned A

theorem Certified.sparse {A : Table 4 8} {s : Square 8} (test : Certified A)
    (oa : IsOA A) (h : Completion A s) : Sparse A s := by
  rcases test with ⟨l,hl⟩ | free
  · exact hl.sparse h
  · exact Eight.sparse oa h free

/-- Only legal, distinguished, externally covered, successfully tested
inputs suffice. The number of representatives is a variable. -/
theorem catalogue_sparse {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species 4 8) ≤ k) (test : ∀ i, Certified (R i))
    {A : Table 4 8} {s : Square 8} (oa : IsOA A) (h : Completion A s) : Sparse A s :=
  (covers_of_records R legal different bound).sparse
    (fun i _ c => (test i).sparse (legal i) c) oa h

end Eight
end Incidence

open Incidence
variable {t n : ℕ} {v : Family t n} {i : Fin t}

/-- Transfer the all-line statement to the actual cells of the selected
output, using any simultaneous labels of the other outputs. -/
theorem LabelsOutside.line_sparse {b : Fin t → Basis n} {L : Fin t → Symbols n}
    {a : Fin t → Cell n → ℂ} (e : LabelsOutside v i b L a) (h : IsFamily v)
    (cert : ∀ A : Table (t+1) n, IsOA A → ∀ s, Completion A s → Sparse A s)
    (j : Coord t) (hj : j ∈ competitors i) (c : Fin n) (z : Cell n) :
    {x | gridLabels L j x = c ∧ inner ℂ (v i x) (v i z) ≠ 0}.ncard ≤ 2 := by
  obtain ⟨k,hk⟩ := (outsideIndex i).surjective ⟨j,hj⟩
  obtain ⟨oa,completion⟩ := e.array h
  have size := cert _ oa _ completion z (k,c)
  have he : {x | gridLabels L j x = c ∧ inner ℂ (v i x) (v i z) ≠ 0} =
      (↑(components (outsideTable i L) (v i) z (k,c)) : Set (Cell n)) := by
    ext x
    simp only [Set.mem_ofPred_eq,mem_coe,mem_components,mem_line,mass_ne,outsideTable,hk]
  rw [he,Set.ncard_coe_finset]
  exact size

/-- The order-eight support reduction under the Hilbert-space family
assumptions of sec:sw. The two classical outputs are hypotheses. -/
theorem sparse_eight {v : Family 3 8} {i : Fin 3} (h : IsFamily v)
    (others : ∀ j, j ≠ i → IsClassical (v j))
    {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species 4 8) ≤ k) (test : ∀ i, Eight.Certified (R i)) :
    ∃ b L a, LabelsOutside v i b L a ∧
      ∀ j ∈ competitors i, ∀ c z,
        {x | gridLabels L j x = c ∧ inner ℂ (v i x) (v i z) ≠ 0}.ncard ≤ 2 := by
  obtain ⟨b,L,a,e⟩ := h.labels_outside others
  exact ⟨b,L,a,e,e.line_sparse h
    (fun _ oa _ c => Eight.catalogue_sparse R legal different bound test oa c)⟩

end Nonclassical
