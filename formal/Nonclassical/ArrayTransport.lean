module

public import Nonclassical.OneLine

/-!
# Relabeling an orthogonal array

An arbitrary reordering of the points, a coordinate permutation and a
separate label permutation at each coordinate act on the completion
problem and on every incidence matrix.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n p : ℕ} {A A' A'' : Table d n} {s : Square n}

structure Relabel (A A' : Table d n) where
  point : Equiv.Perm (Cell n)
  coord : Equiv.Perm (Fin d)
  label : Fin d → Equiv.Perm (Fin n)
  rule : ∀ j z, A' (coord j) (point z) = label j (A j z)

namespace Relabel

def refl (A : Table d n) : Relabel A A := by
  exact ⟨Equiv.refl _,Equiv.refl _,fun _ => Equiv.refl _,fun _ _ => rfl⟩

variable (e : Relabel A A')

def symm : Relabel A' A := by
  refine ⟨e.point.symm,e.coord.symm,fun j => (e.label (e.coord.symm j)).symm,?_⟩
  intro j z
  apply (e.label (e.coord.symm j)).injective
  rw [← e.rule,e.coord.apply_symm_apply,e.point.apply_symm_apply,Equiv.apply_symm_apply]

def trans (f : Relabel A' A'') : Relabel A A'' :=
  ⟨e.point.trans f.point,e.coord.trans f.coord,
   fun j => (e.label j).trans (f.label (e.coord j)),by
    intro j z
    simp only [Equiv.trans_apply,f.rule,e.rule]⟩

def rows : Equiv.Perm (Line d n) := Equiv.prodShear e.coord e.label

lemma line_eq (l : Line d n) (z : Cell n) :
    A l.1 z = l.2 ↔ A' (e.rows l).1 (e.point z) = (e.rows l).2 := by
  change _ ↔ A' (e.coord l.1) (e.point z) = e.label l.1 l.2
  rw [e.rule,Equiv.apply_eq_iff_eq]

lemma on_line (l : Line d n) (z : Cell n) :
    z ∈ line A l ↔ e.point z ∈ line A' (e.rows l) := by
  rw [mem_line,mem_line,e.line_eq]

lemma far_iff (x z : Cell n) :
    z ∈ far A x ↔ e.point z ∈ far A' (e.point x) := by
  rw [mem_far,mem_far]
  constructor
  · intro h j
    obtain ⟨k,rfl⟩ := e.coord.surjective j
    rw [e.rule,e.rule]
    exact fun eq => h k ((e.label k).injective eq)
  · intro h j
    have ne := h (e.coord j)
    rw [e.rule,e.rule] at ne
    exact mt (congrArg (e.label j)) ne

lemma B_iff (x y z : Cell n) :
    z ∈ B A x y ↔ e.point z ∈ B A' (e.point x) (e.point y) := by
  rw [mem_B,mem_B,e.far_iff,e.far_iff]

def columns (x y : Cell n) : ↥(B A x y) ≃ ↥(B A' (e.point x) (e.point y)) :=
  e.point.subtypeEquiv (e.B_iff x y)

def fiber (l : Line d n) : Fiber A l ≃ Fiber A' (e.rows l) :=
  e.point.subtypeEquiv (e.line_eq l)

include e in
lemma oa (h : IsOA A') : IsOA A := by
  intro j k ne
  have pair := h (e.coord j) (e.coord k) (fun d => ne (e.coord.injective d))
  have g := ((e.label j).symm.prodCongr (e.label k).symm).bijective.comp
    (pair.comp e.point.bijective)
  simpa only [Function.comp_def,Equiv.prodCongr_apply,Prod.map_apply,e.rule,
    Equiv.symm_apply_apply] using g

theorem pull (h : Completion A' s) : Completion A (s ∘ e.point) := by
  refine ⟨fun z => h.unit _,fun l => ?_⟩
  obtain ⟨b,hb⟩ := h.basis (e.rows l)
  refine ⟨b.reindex (e.fiber l).symm,?_⟩
  funext z
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm,hb]
  rfl

theorem based_iff : Based (s ∘ e.point) ↔ Based s := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun z => ?_⟩
    obtain ⟨w,rfl⟩ := e.point.surjective z
    exact hb w
  · rintro ⟨b,hb⟩
    exact ⟨b,fun z => hb _⟩

lemma components_iff (s : Square n) (z x : Cell n) (l : Line d n) :
    x ∈ components A (s ∘ e.point) z l ↔
      e.point x ∈ components A' s (e.point z) (e.rows l) := by
  rw [mem_components,mem_components,e.on_line]
  rfl

variable {K : Type*} [Ring K] {x y : Cell n}

lemma entry (l : Line d n) (w : ↥(B A x y)) :
    over K A' (e.point x) (e.point y) (e.rows l) (e.columns x y w) =
    over K A x y l w := by
  rw [over_apply,over_apply]
  exact if_congr (e.line_eq l w.val).symm rfl rfl

lemma mulVec (v : ↥(B A' (e.point x) (e.point y)) → K) (l : Line d n) :
    (over K A' (e.point x) (e.point y)).mulVec v (e.rows l) =
    (over K A x y).mulVec (v ∘ e.columns x y) l := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (e.columns x y)]
  simp only [e.entry,Function.comp_apply]

lemma fullRank (h : FullRank K A x y) : FullRank K A' (e.point x) (e.point y) := by
  intro v w eq
  have eq' : v ∘ e.columns x y = w ∘ e.columns x y := by
    apply h
    funext l
    rw [← e.mulVec,← e.mulVec,eq]
  funext z
  obtain ⟨u,rfl⟩ := (e.columns x y).surjective z
  exact congrFun eq' u

include e in
theorem pass (h : Pass p A) : Pass p A' := by
  obtain ⟨l,hl⟩ := h
  refine ⟨e.rows l,?_⟩
  intro x hx y hy ne
  obtain ⟨z,rfl⟩ := e.point.surjective x
  obtain ⟨w,rfl⟩ := e.point.surjective y
  have tests := hl z ((e.on_line l z).mpr hx) w ((e.on_line l w).mpr hy)
    (fun eq => ne (congrArg e.point eq))
  exact tests.imp e.fullRank e.fullRank

end Relabel

end Nonclassical.Incidence
