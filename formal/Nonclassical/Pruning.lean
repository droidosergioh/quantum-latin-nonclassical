module

public import Nonclassical.LineSupport
public import Mathlib.Data.Finset.Sym

/-!
# Order-independent deletion of unordered pairs

The ternary predicate C z x y is a test for a possible common component.
The combinatorial part works for any test. An unordered edge has to pass
the deletion rule in both orientations.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ}

abbrev Edges (n : ℕ) := Finset (Sym2 (Cell n))
abbrev Test (n : ℕ) := Cell n → Cell n → Cell n → Prop

def initial (A : Table d n) : Edges n :=
  univ.filter (fun q => ∀ z x, q = Sym2.mk z x → z ∈ far A x)

lemma mem_initial {A : Table d n} {z x : Cell n} :
    Sym2.mk z x ∈ initial A ↔ z ∈ far A x := by
  constructor
  · intro h
    exact (mem_filter.mp h).2 z x rfl
  · intro h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro w y eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact mem_far.mpr (fun j => (mem_far.mp h j).symm)

/-- In this orientation, every line through x must offer a surviving y. -/
def Eligible (A : Table d n) (C : Test n) (E : Edges n) (z x : Cell n) : Prop :=
  ∀ l, x ∈ line A l → ∃ y ∈ line A l, x ≠ y ∧ Sym2.mk z y ∈ E ∧ C z x y

def Stable (A : Table d n) (C : Test n) (E : Edges n) : Prop :=
  ∀ z x, Sym2.mk z x ∈ E → Eligible A C E z x

/-- Single legal deletion, with the failing orientation supplied. -/
def Erase (A : Table d n) (C : Test n) (E F : Edges n) : Prop :=
  ∃ z x, Sym2.mk z x ∈ E ∧ ¬ Eligible A C E z x ∧ F = E.erase (Sym2.mk z x)

abbrev Run (A : Table d n) (C : Test n) := Relation.ReflTransGen (Erase A C)

/-- A simultaneous deletion round. Quantifying over representatives of
the unordered pair checks both orientations. -/
def round (A : Table d n) (C : Test n) (E : Edges n) : Edges n := by
  classical
  exact E.filter (fun q => ∀ z x, q = Sym2.mk z x → Eligible A C E z x)

/-- A bounded number of rounds suffices, even if only one pair is
discarded per nonstationary round. -/
def core (A : Table d n) (C : Test n) : Edges n :=
  (round A C)^[(initial A).card] (initial A)

variable {A : Table d n} {C C' : Test n} {E F G : Edges n} {z x : Cell n}

lemma Eligible.mono (h : Eligible A C E z x) (le : E ⊆ F) : Eligible A C F z x := by
  intro l hx
  obtain ⟨y,hy,ne,mem,test⟩ := h l hx
  exact ⟨y,hy,ne,le mem,test⟩

lemma Erase.strict (h : Erase A C E F) : F ⊂ E := by
  obtain ⟨z,x,mem,_,rfl⟩ := h
  exact erase_ssubset mem

theorem Stable.preserved (h : Stable A C G) (sub : G ⊆ E) (step : Erase A C E F) :
    G ⊆ F := by
  obtain ⟨z,x,_,bad,rfl⟩ := step
  intro q hq
  refine mem_erase.mpr ⟨?_,sub hq⟩
  rintro rfl
  exact bad ((h z x hq).mono sub)

theorem run_subset (h : Run A C E F) : F ⊆ E := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ step ih => exact Subset.trans (Finset.ssubset_iff_subset_ne.mp step.strict).1 ih

theorem Stable.survives (h : Stable A C G) (sub : G ⊆ E) (run : Run A C E F) : G ⊆ F := by
  induction run with
  | refl => exact sub
  | tail _ step ih => exact h.preserved ih step

/-- Every unfinished single-edge run can be continued to a stable endpoint. -/
theorem exists_stable (A : Table d n) (C : Test n) (E : Edges n) :
    ∃ F, Run A C E F ∧ Stable A C F := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : Stable A C E
    · exact ⟨E,.refl,h⟩
    unfold Stable at h
    push Not at h
    obtain ⟨z,x,mem,bad⟩ := h
    obtain ⟨F,run,ok⟩ := ih _ (erase_ssubset mem)
    exact ⟨F,.head ⟨z,x,mem,bad,rfl⟩ run,ok⟩

theorem stable_unique (hF : Run A C E F) (sF : Stable A C F)
    (hG : Run A C E G) (sG : Stable A C G) : F = G :=
  Subset.antisymm (sF.survives (run_subset hF) hG) (sG.survives (run_subset hG) hF)

lemma mem_round {q : Sym2 (Cell n)} :
    q ∈ round A C E ↔ q ∈ E ∧ ∀ z x, q = Sym2.mk z x → Eligible A C E z x := by
  classical
  exact mem_filter

lemma round_subset (A : Table d n) (C : Test n) (E : Edges n) : round A C E ⊆ E :=
  fun _ h => (mem_round.mp h).1

lemma Stable.round_subset (h : Stable A C G) (sub : G ⊆ E) : G ⊆ round A C E := by
  intro q hq
  refine mem_round.mpr ⟨sub hq,?_⟩
  rintro z x rfl
  exact (h z x hq).mono sub

lemma round_fixed : round A C E = E ↔ Stable A C E := by
  constructor
  · intro fixed z x mem
    exact (mem_round.mp (show Sym2.mk z x ∈ round A C E by rw [fixed]; exact mem)).2 z x rfl
  · intro stable
    exact Subset.antisymm (round_subset _ _ _) (stable.round_subset Subset.rfl)

theorem rounds_stable {m : ℕ} (size : E.card ≤ m) :
    Stable A C ((round A C)^[m] E) := by
  induction m generalizing E with
  | zero =>
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [Function.iterate_zero_apply,empty]
    intro z x mem
    exact (notMem_empty _ mem).elim
  | succ m ih =>
    by_cases eq : round A C E = E
    · rw [Function.iterate_fixed eq]
      exact round_fixed.mp eq
    rw [Function.iterate_succ_apply]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨round_subset A C E,eq⟩)
    exact ih (by omega)

theorem core_stable (A : Table d n) (C : Test n) : Stable A C (core A C) :=
  rounds_stable le_rfl

theorem rounds_subset (A : Table d n) (C : Test n) (E : Edges n) (m : ℕ) :
    (round A C)^[m] E ⊆ E := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans (round_subset _ _ _) ih

theorem core_subset (A : Table d n) (C : Test n) : core A C ⊆ initial A :=
  rounds_subset _ _ _ _

theorem Stable.subset_core (h : Stable A C E) (sub : E ⊆ initial A) : E ⊆ core A C := by
  unfold core
  generalize (initial A).card = m
  induction m with
  | zero => exact sub
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact h.round_subset ih

/-- Every terminal sequence of legal single deletions agrees with the
bounded parallel algorithm. -/
theorem terminal_eq_core (run : Run A C (initial A) E) (done : Stable A C E) :
    E = core A C :=
  Subset.antisymm (done.subset_core (run_subset run))
    ((core_stable A C).survives (core_subset A C) run)

theorem run_core (A : Table d n) (C : Test n) : Run A C (initial A) (core A C) := by
  obtain ⟨E,run,done⟩ := exists_stable A C (initial A)
  rw [← terminal_eq_core run done]
  exact run

/-- Only collinear pairs can be queried by the deletion rule. -/
theorem core_mono (le : ∀ z x y, Collinear A x y → C z x y → C' z x y) :
    core A C ⊆ core A C' := by
  have stable : Stable A C' (core A C) := by
    intro z x mem l hx
    obtain ⟨y,hy,ne,hy',possible⟩ := core_stable A C z x mem l hx
    exact ⟨y,hy,ne,hy',le z x y (collinear hx hy ne) possible⟩
  exact stable.subset_core (core_subset _ _)

end Nonclassical.Incidence
