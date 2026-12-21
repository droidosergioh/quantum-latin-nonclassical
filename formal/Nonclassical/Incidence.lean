module

public import Nonclassical.Classical
public import Nonclassical.ZeroSum

/-!
# Orthogonal arrays, completions and the incidence matrix of a pair

The point set is a carrier of size n². No two coordinates are privileged.
All line labels are retained, even for the kernel test on just one line.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset

abbrev Table (d n : ℕ) := Fin d → Symbols n
abbrev Line (d n : ℕ) := Fin d × Fin n

variable {d n : ℕ} {A : Table d n} {s : Square n} {x y z : Cell n} {l : Line d n}

def IsOA (A : Table d n) : Prop :=
  ∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z))

def line (A : Table d n) (l : Line d n) : Finset (Cell n) :=
  univ.filter (fun z => A l.1 z = l.2)

lemma mem_line : z ∈ line A l ↔ A l.1 z = l.2 := by simp [line]

abbrev Fiber (A : Table d n) (l : Line d n) := {z : Cell n // A l.1 z = l.2}

structure Completion (A : Table d n) (s : Square n) : Prop where
  unit : ∀ z, ‖s z‖ = 1
  basis : ∀ l, IsBasis (fun z : Fiber A l => s z.val)

def Collinear (A : Table d n) (x y : Cell n) : Prop :=
  x ≠ y ∧ ∃ j, A j x = A j y

lemma collinear (hx : x ∈ line A l) (hy : y ∈ line A l) (ne : x ≠ y) : Collinear A x y :=
  ⟨ne,l.1,(mem_line.mp hx).trans (mem_line.mp hy).symm⟩

def far (A : Table d n) (x : Cell n) : Finset (Cell n) :=
  univ.filter (fun z => ∀ j, A j z ≠ A j x)

lemma mem_far : z ∈ far A x ↔ ∀ j, A j z ≠ A j x := by simp [far]

def B (A : Table d n) (x y : Cell n) : Finset (Cell n) := far A x ∩ far A y

lemma mem_B : z ∈ B A x y ↔ z ∈ far A x ∧ z ∈ far A y := mem_inter

/-- The actual d*n rows and the subtype of common allowed points as columns. -/
def incidence (A : Table d n) (x y : Cell n) : Matrix (Line d n) ↥(B A x y) ℤ :=
  Matrix.of (fun l z => if A l.1 z.val = l.2 then 1 else 0)

def over (K : Type*) [Ring K] (A : Table d n) (x y : Cell n) :
    Matrix (Line d n) ↥(B A x y) K :=
  (incidence A x y).map (fun a => (a : K))

lemma over_apply {K : Type*} [Ring K] (w : ↥(B A x y)) :
    over K A x y l w = if A l.1 w.val = l.2 then 1 else 0 := by
  by_cases e : A l.1 w.val = l.2 <;> simp [over,incidence,e]

namespace Completion
variable (h : Completion A s)
include h

theorem orthogonal (c : Collinear A x y) : inner ℂ (s x) (s y) = 0 := by
  obtain ⟨ne,j,hj⟩ := c
  obtain ⟨b,hb⟩ := h.basis (j,A j y)
  have e := b.orthonormal.inner_eq_zero
    (show (⟨x,hj⟩ : Fiber A (j,A j y)) ≠ ⟨y,rfl⟩ from
      fun t => ne (congrArg Subtype.val t))
  rw [hb] at e
  exact e

lemma far_of_hit (ne : x ≠ z) (hit : mass s x z ≠ 0) : z ∈ far A x :=
  mem_far.mpr (fun j eq => mass_ne.mp hit (h.orthogonal ⟨ne,j,eq.symm⟩))

lemma cross_mem (c : Collinear A x y) (hit : crossTerm s x y z ≠ 0) : z ∈ B A x y := by
  obtain ⟨hx,hy⟩ := crossTerm_ne.mp hit
  have xy := h.orthogonal c
  refine mem_B.mpr ⟨h.far_of_hit ?_ hx,h.far_of_hit ?_ hy⟩
  · rintro rfl
    exact mass_ne.mp hy (inner_eq_zero_symm.mp xy)
  · rintro rfl
    exact mass_ne.mp hx xy

lemma sum_cross_line (x y : Cell n) (l : Line d n) :
    ∑ z ∈ line A l, crossTerm s x y z = inner ℂ (s x) (s y) := by
  obtain ⟨b,hb⟩ := h.basis l
  have e := b.sum_inner_mul_inner (s x) (s y)
  rw [hb] at e
  rw [sum_subtype (line A l) (fun _ => mem_line)]
  exact e

end Completion

/-- Multiplication by the incidence matrix is line summation when the
coefficient function vanishes away from the column set. -/
theorem mulVec_line {K : Type*} [Ring K] (f : Cell n → K)
    (support : ∀ z, z ∉ B A x y → f z = 0) (l : Line d n) :
    (over K A x y).mulVec (fun z => f z.val) l = ∑ z ∈ line A l, f z := by
  let g (z : Cell n) := if A l.1 z = l.2 then f z else 0
  calc
    _ = ∑ z : ↥(B A x y), g z.val := by
      simp only [Matrix.mulVec,dotProduct,over_apply,ite_mul,one_mul,zero_mul,g]
    _ = ∑ z ∈ B A x y, g z := (sum_subtype _ (fun _ => Iff.rfl) g).symm
    _ = ∑ z, g z := by
      apply sum_subset (subset_univ _)
      intro z _ hz
      simp [g,support z hz]
    _ = _ := by rw [line,sum_filter]

/-- Lemma l:inc, including the two endpoints in the zero extension. -/
theorem l_inc (h : Completion A s) (c : Collinear A x y) :
    (∀ z, z ∉ B A x y → crossTerm s x y z = 0) ∧
    (over ℂ A x y).mulVec (fun z => crossTerm s x y z.val) = 0 := by
  have off (z) (hz : z ∉ B A x y) : crossTerm s x y z = 0 := by
    by_contra hit
    exact hz (h.cross_mem c hit)
  refine ⟨off,funext (fun l => ?_)⟩
  rw [mulVec_line _ off,h.sum_cross_line,h.orthogonal c]
  rfl

end Nonclassical.Incidence
