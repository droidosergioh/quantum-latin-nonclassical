module

public import Nonclassical.SwitchCatalogue

/-!
# Completions with prescribed classical companions

The label table, the bases and the phases of all other outputs are
held fixed. No previously completed family is assumed. The selected
slot is the only one changed by Function.update.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence
variable {n t : ℕ} {v : Family t n} {i : Fin t} {b : Fin t → Basis n}
    {L : Fin t → Symbols n} {a : Fin t → Cell n → ℂ}

lemma outside_pair (oa : IsOA (outsideTable i L)) {j k : Coord t}
    (hj : j ≠ .inl i) (hk : k ≠ .inl i) (ne : j ≠ k) :
    Function.Bijective (fun z => (gridLabels L j z,gridLabels L k z)) := by
  obtain ⟨r,hr⟩ := (outsideIndex i).surjective ⟨j,mem_competitors.mpr hj⟩
  obtain ⟨q,hq⟩ := (outsideIndex i).surjective ⟨k,mem_competitors.mpr hk⟩
  have diff : r ≠ q := by
    rintro rfl
    exact ne (congrArg Subtype.val (hr.symm.trans hq))
  simpa only [outsideTable,hr,hq] using oa r q diff

lemma fixed_completion (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (b j) (L j) (a j)) (h : IsFamily v) :
    Completion (outsideTable i L) (v i) := by
  have labels : LabelsOutside v i b L a := by
    refine ⟨others,?_,fun _ hj _ hk ne =>
      outside_pair oa (mem_competitors.mp hj) (mem_competitors.mp hk) ne⟩
    intro j hj x y
    rcases j with j | u
    · exact (others j (fun eq => mem_competitors.mp hj (congrArg Sum.inl eq))).label_iff
        (h.square j) _ _
    · cases u
      · rw [coord_col_inner]
        by_cases e : x.2 = y.2 <;> simp [gridLabels,e]
      · rw [coord_row_inner]
        by_cases e : x.1 = y.1 <;> simp [gridLabels,e]
  exact (labels.array h).2

lemma fixed_family (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (b j) (L j) (a j))
    (h : Completion (outsideTable i L) (v i)) : IsFamily v := by
  have unit (j : Fin t) (z : Cell n) : ‖v j z‖ = 1 := by
    by_cases ne : j = i
    · rw [ne]
      exact h.unit z
    · rw [(others j ne).entry,norm_smul,(others j ne).phase,(b j).orthonormal.norm_eq_one,one_mul]
  have hit {j : Fin t} {x y : Cell n} (ne : j ≠ i)
      (nz : inner ℂ (v j x) (v j y) ≠ 0) : gridLabels L (.inl j) x = gridLabels L (.inl j) y := by
    by_contra diff
    apply nz
    rw [(others j ne).entry,(others j ne).entry,inner_smul_left,inner_smul_right,
      (b j).orthonormal.inner_eq_zero (show L j x ≠ L j y from diff),mul_zero,mul_zero]
  have vanish (j : Fin t) {k : Coord t} (hk : k ≠ .inl i) (ne : .inl j ≠ k)
      {x y : Cell n} (xy : x ≠ y) (eq : gridLabels L k x = gridLabels L k y) :
      inner ℂ (v j x) (v j y) = 0 := by
    by_cases hj : j = i
    · obtain ⟨u,hu⟩ := (outsideIndex i).surjective ⟨k,mem_competitors.mpr hk⟩
      rw [hj]
      exact h.orthogonal ⟨xy,u,by simpa only [outsideTable,hu] using eq⟩
    · by_contra nz
      exact xy ((outside_pair oa (by simp [hj]) hk ne).injective (Prod.ext (hit hj nz) eq))
  apply family_of_incompatible v unit
  · intro j x y xy eq
    exact vanish j (k := .inr true) (by simp) (by simp) xy eq
  · intro j x y xy eq
    exact vanish j (k := .inr false) (by simp) (by simp) xy eq
  · intro j k jk x y xy hj hk
    by_cases ji : j = i
    · have ki : k ≠ i := fun e => jk (ji.trans e.symm)
      exact hj (vanish j (by simp [ki]) (by simp [jk]) xy (hit ki hk))
    · exact hk (vanish k (by simp [ji]) (by simp [jk.symm]) xy (hit ji hj))

/-- The selected slot is free. The companion labels need only satisfy
the two-coordinate projection tests and the given realizations. -/
theorem update_iff_completion (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (b j) (L j) (a j)) (s : Square n) :
    IsFamily (Function.update v i s) ↔ Completion (outsideTable i L) s := by
  have keep (j) (ne : j ≠ i) :
      Realizes (Function.update v i s j) (b j) (L j) (a j) := by
    simpa [ne] using others j ne
  simpa using
    (show IsFamily (Function.update v i s) ↔
      Completion (outsideTable i L) (Function.update v i s i) from
      ⟨fixed_completion oa keep,fixed_family oa keep⟩)

section Eight
variable {v : Family 3 8} {i : Fin 3} {b : Fin 3 → Basis 8}
    {L : Fin 3 → Symbols 8} {a : Fin 3 → Cell 8 → ℂ}

/-- For prescribed companions the only remaining obstruction to an
extra output with q rays is a finite matching condition on their array. -/
theorem fixed_spectrum (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (b j) (L j) (a j))
    (test : Eight.Certified (outsideTable i L)) (q : ℕ) :
    (∃ s, IsFamily (Function.update v i s) ∧ rayCount s = q) ↔
      ∃ j, q = 8 + 2*j ∧ HasMatching (outsideTable i L) j := by
  simp only [update_iff_completion oa others]
  exact Eight.spectrum oa test q

theorem fixed_nonclassical (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (b j) (L j) (a j))
    (test : Eight.Certified (outsideTable i L)) :
    (∃ s, IsFamily (Function.update v i s) ∧ IsNonclassical s) ↔
      ∃ T, Transversals (outsideTable i L) T ∧
        ∃ x y, x ≠ y ∧ Separated (outsideTable i L) T x y := by
  rw [← Eight.admits_iff oa test]
  apply exists_congr
  intro s
  have eq := update_iff_completion oa others s
  rw [← eq]
  apply and_congr_right
  intro h
  have hs : IsSquare s := by simpa using h.square i
  rw [based_iff_classical hs,classical_iff hs,not_not]

end Eight

end Nonclassical
