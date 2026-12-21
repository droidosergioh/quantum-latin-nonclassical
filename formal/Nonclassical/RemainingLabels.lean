module

public import Nonclassical.Coordinates

/-!
# Classical labels outside a selected output

The two added coordinates use the actual grid indices. On any set of
classical output coordinates, one choice of labels per output works
simultaneously for all pairs, including pairs with grid coordinates.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i : Fin t}

lemma Realizes.label_iff {s : Square n} {B : Basis n} {L : Symbols n} {a : Cell n → ℂ}
    (e : Realizes s B L a) (hs : IsSquare s) (x y : Cell n) :
    L x = L y ↔ inner ℂ (s x) (s y) ≠ 0 := by
  constructor
  · intro he
    apply hs.inner_ne_of_ray_eq
    rw [e.ray_eq, e.ray_eq,he]
  · intro hit
    by_contra diff
    apply hit
    rw [e.entry x,e.entry y,inner_smul_left,inner_smul_right,
      B.orthonormal.inner_eq_zero diff,mul_zero,mul_zero]

/-- Row and column are labels of the grid itself. -/
def gridLabels (L : Fin t → Symbols n) : Coord t → Symbols n
  | .inl j => L j
  | .inr true => Prod.fst
  | .inr false => Prod.snd

/-- Only indices other than i carry conditions on the output labels.
Each such output uses one basis and one system of cell phases. -/
structure LabelsOutside (v : Family t n) (i : Fin t) (B : Fin t → Basis n)
    (L : Fin t → Symbols n) (a : Fin t → Cell n → ℂ) : Prop where
  realize : ∀ j, j ≠ i → Realizes (v j) (B j) (L j) (a j)
  hit : ∀ j ∈ competitors i, ∀ x y, gridLabels L j x = gridLabels L j y ↔
    inner ℂ (coord v j x) (coord v j y) ≠ 0
  pair : ∀ j ∈ competitors i, ∀ k ∈ competitors i, j ≠ k →
    Function.Bijective (fun x => (gridLabels L j x,gridLabels L k x))

theorem IsFamily.labels_outside (h : IsFamily v)
    (others : ∀ j, j ≠ i → IsClassical (v j)) :
    ∃ B L a, LabelsOutside v i B L a := by
  have one (j : Fin t) : ∃ B L a, j ≠ i → Realizes (v j) B L a := by
    by_cases ne : j ≠ i
    · obtain ⟨B,L,a,e⟩ := others j ne
      exact ⟨B,L,a,fun _ => e⟩
    · exact ⟨EuclideanSpace.basisFun (Fin n) ℂ,Prod.fst,fun _ => 1,
        fun d => False.elim (ne d)⟩
  choose B L a e using one
  have hit (j) (hj : j ∈ competitors i) (x y : Cell n) :
      gridLabels L j x = gridLabels L j y ↔ inner ℂ (coord v j x) (coord v j y) ≠ 0 := by
    rcases j with j | b
    · have ne : j ≠ i := fun d => mem_competitors.mp hj (congrArg Sum.inl d)
      exact (e j ne).label_iff (h.square j) x y
    · cases b
      · rw [coord_col_inner]
        by_cases he : x.2 = y.2 <;> simp [gridLabels,he]
      · rw [coord_row_inner]
        by_cases he : x.1 = y.1 <;> simp [gridLabels,he]
  refine ⟨B,L,a,e,hit,?_⟩
  intro j hj k hk diff
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro x y he
  obtain ⟨ej,ek⟩ := Prod.mk.inj he
  by_contra d
  exact (hit k hk x y).mp ek ((h.coord_pair diff).exclusive d ((hit j hj x y).mp ej))

/-- The selected output supplies a basis along every label class
of any competing coordinate. -/
theorem LabelsOutside.line_basis {B : Fin t → Basis n} {L : Fin t → Symbols n}
    {a : Fin t → Cell n → ℂ} (e : LabelsOutside v i B L a) (h : IsFamily v)
    {j : Coord t} (hj : j ∈ competitors i) (b : Fin n) :
    IsBasis (fun z : {z : Cell n // gridLabels L j z = b} => v i z.val) := by
  have choose_other : ∃ k ∈ competitors i, j ≠ k := by
    by_cases d : j = .inr true
    · exact ⟨.inr false,mem_competitors.mpr (by simp),by simp [d]⟩
    · exact ⟨.inr true,mem_competitors.mpr (by simp),d⟩
  obtain ⟨k,hk,d⟩ := choose_other
  have bij := e.pair j hj k hk d
  let T := {z : Cell n // gridLabels L j z = b}
  have eq : Function.Bijective (fun z : T => gridLabels L k z.val) := by
    constructor
    · intro x y he
      exact Subtype.ext (bij.injective (Prod.ext (x.property.trans y.property.symm) he))
    · intro c
      obtain ⟨z,hz⟩ := bij.surjective (b,c)
      exact ⟨⟨z,congrArg Prod.fst hz⟩,congrArg Prod.snd hz⟩
  have on : Orthonormal ℂ (fun z : T => v i z.val) := by
    refine ⟨fun z => (h.square i).unit z.val,?_⟩
    intro x y diff
    exact (h.coord_pair (mem_competitors.mp hj)).exclusive (mt Subtype.ext diff)
      ((e.hit j hj x.val y.val).mp (x.property.trans y.property.symm))
  have card : Fintype.card T = n := (Fintype.card_eq.mpr
    ⟨Equiv.ofBijective _ eq⟩).trans (Fintype.card_fin n)
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa [Space] using card)
  exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

end Nonclassical
