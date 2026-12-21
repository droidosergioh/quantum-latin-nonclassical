module

public import Nonclassical.SevenModuli
public import Nonclassical.SevenLines
public import Nonclassical.Strict

/-! # The order-seven upper bound of sec:seven and the n-4 consequence -/

@[expose] public section
noncomputable section

namespace Nonclassical
variable {n t : ℕ} {v : Family t n}

/-- Three outputs at order seven force simultaneous classicality. -/
theorem analytic_seven {w : Family 3 7} (h : IsFamily w) : HasClassicalLabels w := by
  apply h.classical_labels_iff.mpr
  intro i
  apply (classical_iff (h.square i)).mpr
  intro nc
  obtain ⟨A,flat⟩ := Seven.flat_of_nonclassical h nc
  exact Seven.no_flat flat

/-- The order-seven bound with an arbitrary family size. -/
theorem seven_upper {w : Family t 7} (h : IsFamily w) (nc : ∃ i, IsNonclassical (w i)) :
    t ≤ 2 := by
  by_contra! big
  obtain ⟨i,hi⟩ := nc
  obtain ⟨u,j,hu,eq⟩ := h.retaining (t := 3) (by decide) big i
  rw [← eq] at hi
  exact (classical_iff (hu.square j)).mp (hu.classical_labels_iff.mp (analytic_seven hu) j) hi

/-- For every n ≥ 7, all families of at least n-4 outputs are classical. -/
theorem four_deficit (hn : 7 ≤ n) (le : n-4 ≤ t) (h : IsFamily v) :
    HasClassicalLabels v := by
  by_cases eight : 8 ≤ n
  · exact four_deficit_ge_eight h eight le
  obtain rfl : n = 7 := by omega
  apply h.classical_labels_iff.mpr
  intro i
  apply (classical_iff (h.square i)).mpr
  intro nc
  have := seven_upper h ⟨i,nc⟩
  omega

theorem four_deficit_exact (hn : 7 ≤ n) {w : Family (n-4) n} (h : IsFamily w) :
    HasClassicalLabels w := four_deficit hn le_rfl h

theorem five_gap (hn : 7 ≤ n) (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    t+5 ≤ n := by
  obtain ⟨i,hi⟩ := nc
  by_contra! small
  have labels := four_deficit hn (by omega : n-4 ≤ t) h
  exact (classical_iff (h.square i)).mp (h.classical_labels_iff.mp labels i) hi

theorem four_deficit_set {S : Set (Square n)} (hn : 7 ≤ n) (le : n-4 ≤ S.ncard)
    (hs : ∀ s ∈ S, IsSquare s) (hp : S.Pairwise IsOrthogonal) :
    ∀ s ∈ S, IsClassical s := by
  intro s hm
  obtain ⟨w,i,h,rfl⟩ := family_of_member (t := S.ncard) (by omega) rfl hs hp hm
  exact h.classical_labels_iff.mp (four_deficit hn le h) i

theorem seven_set {S : Set (Square 7)} (hs : ∀ s ∈ S, IsSquare s)
    (hp : S.Pairwise IsOrthogonal) (nc : ∃ s ∈ S, IsNonclassical s) : S.ncard ≤ 2 := by
  by_contra! big
  obtain ⟨s,hm,hi⟩ := nc
  exact (classical_iff (hs s hm)).mp (four_deficit_set (by decide) big hs hp s hm) hi

end Nonclassical
