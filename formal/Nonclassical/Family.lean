module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Tactic.Linarith

/-!
# Families of orthogonal quantum Latin squares

The basis conditions involve actual complex Hilbert spaces and their
Hilbert tensor products. No condition on repeated rays is part of a family.
A ray is the complex subspace spanned by a vector.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
open scoped TensorProduct

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Square (n : ℕ) := Cell n → Space n
abbrev Family (t n : ℕ) := Fin t → Square n

variable {n t : ℕ}

def IsBasis {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : I → V) : Prop := ∃ B : OrthonormalBasis I ℂ V, ⇑B = v

structure IsSquare (s : Square n) : Prop where
  row : ∀ r, IsBasis (fun c => s (r,c))
  col : ∀ c, IsBasis (fun r => s (r,c))

def IsOrthogonal (s w : Square n) : Prop :=
  IsBasis (fun z => s z ⊗ₜ[ℂ] w z)

structure IsFamily (v : Family t n) : Prop where
  square : ∀ i, IsSquare (v i)
  pair : ∀ i j, i ≠ j → IsOrthogonal (v i) (v j)

def ray (u : Space n) : Submodule ℂ (Space n) := Submodule.span ℂ {u}

theorem ray_eq_iff (u w : Space n) :
    ray u = ray w ↔ ∃ a : ℂ, a ≠ 0 ∧ w = a • u := by
  rw [ray, ray, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, a.ne_zero, ha.symm⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨Units.mk0 a ha, e.symm⟩

def rowRays (s : Square n) (r : Fin n) : Set (Submodule ℂ (Space n)) :=
  Set.range (fun c => ray (s (r,c)))

/-- Two rows have different sets of rays. -/
def IsNonclassical (s : Square n) : Prop :=
  ∃ r q : Fin n, rowRays s r ≠ rowRays s q

/-- Some cell has two nonzero coefficients in one other row. -/
def TwoProjections (s : Square n) : Prop :=
  ∃ (x : Cell n) (r : Fin n), x.1 ≠ r ∧ ∃ c d : Fin n, c ≠ d ∧
    inner ℂ (s x) (s (r,c)) ≠ 0 ∧ inner ℂ (s x) (s (r,d)) ≠ 0

/-- Orient the unequal rows so that the second one is missing a ray of the first. -/
theorem nonclassical_iff_missing (s : Square n) :
    IsNonclassical s ↔ ∃ (x : Cell n) (r : Fin n), ∀ c, ray (s x) ≠ ray (s (r,c)) := by
  constructor
  · rintro ⟨r,q,h⟩
    by_contra! hall
    have sub (a b : Fin n) : rowRays s a ⊆ rowRays s b := by
      rintro _ ⟨c,rfl⟩
      obtain ⟨d,hd⟩ := hall (a,c) b
      exact ⟨d,hd.symm⟩
    exact h (Set.Subset.antisymm (sub r q) (sub q r))
  · rintro ⟨x,r,h⟩
    refine ⟨x.1,r,fun he => ?_⟩
    have hx : ray (s x) ∈ rowRays s x.1 := ⟨x.2,rfl⟩
    rw [he] at hx
    obtain ⟨c,hc⟩ := hx
    exact h c hc.symm

def overlap (s : Square n) (x y : Cell n) : ℝ := ‖inner ℂ (s x) (s y)‖
def weight (s : Square n) (u : Space n) (z : Cell n) : ℝ := ‖inner ℂ u (s z)‖ ^ 2
def mass (s : Square n) (x z : Cell n) : ℝ := overlap s x z ^ 2

lemma overlap_symm (s : Square n) (x y : Cell n) : overlap s x y = overlap s y x :=
  norm_inner_symm _ _

lemma overlap_nonneg (s : Square n) (x y : Cell n) : 0 ≤ overlap s x y :=
  norm_nonneg _

lemma mass_nonneg (s : Square n) (x y : Cell n) : 0 ≤ mass s x y :=
  sq_nonneg _

lemma mass_ne {s : Square n} {x y : Cell n} :
    mass s x y ≠ 0 ↔ inner ℂ (s x) (s y) ≠ 0 := by
  simp [mass, overlap]

namespace IsSquare
variable {s : Square n} (h : IsSquare s)
include h

theorem unit (x : Cell n) : ‖s x‖ = 1 := by
  obtain ⟨B,hB⟩ := h.row x.1
  simpa only [hB] using B.orthonormal.norm_eq_one x.2

lemma nz (x : Cell n) : s x ≠ 0 := norm_ne_zero_iff.mp ((h.unit x).trans_ne one_ne_zero)

lemma overlap_self (x : Cell n) : overlap s x x = 1 := by
  simp [overlap, inner_self_eq_norm_sq_to_K, h.unit]

lemma overlap_le (x y : Cell n) : overlap s x y ≤ 1 := by
  simpa only [overlap, h.unit, mul_one] using (norm_inner_le_norm (𝕜 := ℂ) (s x) (s y))

lemma mass_le (x y : Cell n) : mass s x y ≤ 1 := by
  simpa only [mass, one_pow] using
    (sq_le_sq₀ (overlap_nonneg s x y) zero_le_one).mpr (h.overlap_le x y)

lemma overlap_eq_one_iff (x y : Cell n) :
    overlap s x y = 1 ↔ ray (s x) = ray (s y) := by
  rw [ray_eq_iff]
  simpa only [overlap, h.unit, mul_one] using
    (norm_inner_eq_norm_iff (𝕜 := ℂ) (h.nz x) (h.nz y))

lemma overlap_lt {x y : Cell n} (he : ray (s x) ≠ ray (s y)) : overlap s x y < 1 :=
  lt_of_le_of_ne (h.overlap_le x y) (mt (h.overlap_eq_one_iff x y).mp he)

lemma along_row {x y : Cell n} (hne : x ≠ y) (he : x.1 = y.1) :
    inner ℂ (s x) (s y) = 0 := by
  obtain ⟨B,hB⟩ := h.row x.1
  have e := B.orthonormal.inner_eq_zero
    (show x.2 ≠ y.2 from fun h₂ => hne (Prod.ext he h₂))
  rw [hB] at e
  change inner ℂ (s x) (s (x.1,y.2)) = 0 at e
  rw [he] at e
  exact e

lemma along_col {x y : Cell n} (hne : x ≠ y) (he : x.2 = y.2) :
    inner ℂ (s x) (s y) = 0 := by
  obtain ⟨B,hB⟩ := h.col x.2
  have e := B.orthonormal.inner_eq_zero
    (show x.1 ≠ y.1 from fun h₁ => hne (Prod.ext h₁ he))
  rw [hB] at e
  change inner ℂ (s x) (s (y.1,x.2)) = 0 at e
  rw [he] at e
  exact e

lemma row_weight (u : Space n) (r : Fin n) :
    ∑ c, weight s u (r,c) = ‖u‖ ^ 2 := by
  obtain ⟨B,hB⟩ := h.row r
  simpa only [weight,hB] using B.sum_sq_norm_inner_left u

lemma col_weight (u : Space n) (c : Fin n) :
    ∑ r, weight s u (r,c) = ‖u‖ ^ 2 := by
  obtain ⟨B,hB⟩ := h.col c
  simpa only [weight,hB] using B.sum_sq_norm_inner_left u

theorem total_weight (u : Space n) : ∑ z, weight s u z = n * ‖u‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp [h.row_weight]

lemma row_mass (x : Cell n) (r : Fin n) : ∑ c, mass s x (r,c) = 1 := by
  change ∑ c, weight s (s x) (r,c) = 1
  rw [h.row_weight, h.unit, one_pow]

lemma col_mass (x : Cell n) (c : Fin n) : ∑ r, mass s x (r,c) = 1 := by
  change ∑ r, weight s (s x) (r,c) = 1
  rw [h.col_weight, h.unit, one_pow]

lemma total_mass (x : Cell n) : ∑ z, mass s x z = n := by
  change ∑ z, weight s (s x) z = n
  rw [h.total_weight, h.unit, one_pow, mul_one]

/-- Row resolutions of the identity, followed by the triangle inequality. -/
lemma resolution (x y : Cell n) :
    n * overlap s x y ≤ ∑ z, overlap s x z * overlap s y z := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _r : Fin n, overlap s x y := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      obtain ⟨B,hB⟩ := h.row r
      have e := norm_sum_le univ (fun c => inner ℂ (s x) (B c) * inner ℂ (B c) (s y))
      rw [B.sum_inner_mul_inner] at e
      simp only [norm_mul, norm_inner_symm (𝕜 := ℂ) _ (s y), hB] at e
      rw [norm_inner_symm (s y) (s x)] at e
      exact e

end IsSquare

namespace IsOrthogonal
variable {s w : Square n} (h : IsOrthogonal s w)
include h

/-- At most one of two different coordinates can be nonorthogonal off the diagonal. -/
lemma exclusive {x z : Cell n} (hx : x ≠ z) (hs : inner ℂ (s x) (s z) ≠ 0) :
    inner ℂ (w x) (w z) = 0 := by
  obtain ⟨B,hB⟩ := h
  have e := B.orthonormal.inner_eq_zero hx
  rw [hB, TensorProduct.inner_tmul] at e
  exact (mul_eq_zero.mp e).resolve_left hs

/-- Parseval for an arbitrary simple tensor in the cellwise product basis. -/
theorem joint_weight (u v : Space n) :
    ∑ z, weight s u z * weight w v z = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨B,hB⟩ := h
  have e := B.sum_sq_norm_inner_left (u ⊗ₜ[ℂ] v)
  simp only [hB, TensorProduct.inner_tmul, TensorProduct.norm_tmul, norm_mul, mul_pow] at e
  exact e

end IsOrthogonal

/-- The nonzero positions when the vector at x is compared with row r. -/
def support (s : Square n) (x : Cell n) (r : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun c => inner ℂ (s x) (s (r,c)) ≠ 0)

lemma mem_support {s : Square n} {x : Cell n} {r c : Fin n} :
    c ∈ support s x r ↔ inner ℂ (s x) (s (r,c)) ≠ 0 := by
  classical
  simp [support]

namespace IsSquare
variable {s : Square n} (h : IsSquare s)
include h

lemma support_mass (x : Cell n) (r : Fin n) :
    ∑ c ∈ support s x r, mass s x (r,c) = 1 := by
  classical
  unfold support
  rw [sum_filter_of_ne (fun _ _ => mass_ne.mp), h.row_mass]

lemma support_nonempty (x : Cell n) (r : Fin n) : (support s x r).Nonempty := by
  obtain ⟨c,hc,_⟩ := exists_ne_zero_of_sum_ne_zero
    ((h.support_mass x r).trans_ne one_ne_zero)
  exact ⟨c,hc⟩

lemma support_iff_missing (x : Cell n) (r : Fin n) :
    1 < (support s x r).card ↔ ∀ c, ray (s x) ≠ ray (s (r,c)) := by
  constructor
  · intro hn c hc
    obtain ⟨a,_,he⟩ := (ray_eq_iff _ _).mp hc.symm
    have single (d : Fin n) (hd : d ∈ support s x r) : d = c := by
      by_contra hdc
      apply mem_support.mp hd
      have hz := h.along_row (x := (r,c)) (y := (r,d))
        (fun e => hdc (congrArg Prod.snd e.symm)) rfl
      rw [he, inner_smul_left, hz, mul_zero]
    exact (not_lt_of_ge (card_le_one.mpr
      (fun a ha b hb => (single a ha).trans (single b hb).symm))) hn
  · intro miss
    by_contra! small
    have one : (support s x r).card = 1 :=
      le_antisymm small (card_pos.mpr (h.support_nonempty x r))
    obtain ⟨c,hc⟩ := card_eq_one.mp one
    have hm := h.support_mass x r
    rw [hc, sum_singleton, mass] at hm
    apply miss c
    apply (h.overlap_eq_one_iff _ _).mp
    exact (sq_eq_sq₀ (overlap_nonneg _ _ _) zero_le_one).mp (by rwa [one_pow])

end IsSquare

/-- The set-of-rays and two-coefficient definitions agree for a quantum Latin square. -/
theorem nonclassical_iff_two {s : Square n} (h : IsSquare s) :
    IsNonclassical s ↔ TwoProjections s := by
  rw [nonclassical_iff_missing]
  constructor
  · rintro ⟨x,r,miss⟩
    have hr : x.1 ≠ r := by
      rintro rfl
      exact miss x.2 rfl
    obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp ((h.support_iff_missing x r).mpr miss)
    exact ⟨x,r,hr,c,d,hcd,mem_support.mp hc,mem_support.mp hd⟩
  · rintro ⟨x,r,_,c,d,hcd,hc,hd⟩
    exact ⟨x,r,(h.support_iff_missing x r).mp
      (one_lt_card.mpr ⟨c,mem_support.mpr hc,d,mem_support.mpr hd,hcd⟩)⟩

end Nonclassical
