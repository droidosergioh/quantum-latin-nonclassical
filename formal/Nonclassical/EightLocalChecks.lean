import Nonclassical.EightSigns
import Nonclassical.FlatChecks

/-! Conditional order-eight calculations, checked before the final obstruction. -/

namespace Nonclassical.Checks
open Finset Incidence

theorem signs_check (S : Finset (Finset (Fin 8))) (four : ∀ X ∈ S, X.card = 4)
    (even : ∀ X ∈ S, ∀ Y ∈ S, Even (X ∩ Y).card) : S.card ≤ 14 :=
  Signs.fourteen (D := univ) (by simp) (fun _ _ => subset_univ _) four even

variable (A : Fin 5 → Fin 8 × Fin 8 → Fin 8)
  (s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8)) (h : FlatData A s 2)

noncomputable def onEight (j : Fin 5) (a : Fin 8) (x : Fin 8 × Fin 8) :
    Finset (Fin 8 × Fin 8) := by
  classical
  exact (univ.filter (fun z => A j z = a)).filter (fun z => inner ℂ (s z) (s x) ≠ 0)

lemma onEight_eq (j : Fin 5) (a : Fin 8) (x : Fin 8 × Fin 8) :
    onEight A s j a x = components A s x (j,a) := by
  classical
  ext z
  simp only [onEight,mem_filter,mem_univ,true_and,mem_components,mem_line,mass_ne]

include h

lemma tight_eight : Tight (t := 4) A s 2 :=
  ⟨(flat_data_check A s (by decide : 0 < 2)).mpr h,by decide,by decide,by decide⟩

theorem phases_check (x y : Fin 8 × Fin 8) (ne : x ≠ y)
    (orth : inner ℂ (s x) (s y) = 0) :
    let F (z) := inner ℂ (s x) (s z) * inner ℂ (s z) (s y)
    let T := univ.filter (fun z => (∀ j, A j z ≠ A j x) ∧ (∀ j, A j z ≠ A j y))
    ∃ c : ℂ, c ≠ 0 ∧ T.image F = {c,-c} ∧
      (T.filter fun z => F z = c).card = 6 ∧ (T.filter fun z => F z = -c).card = 6 := by
  intro F T
  have f := tight_eight A s h
  have col : Collinear A x y := (far_or_collinear ne).resolve_left (fun a => f.toFlat.hit a orth)
  have eq : T = B A x y := by ext z; simp only [T,mem_filter,mem_univ,true_and,mem_B,mem_far]
  rw [eq]
  exact Four.phases f col

theorem supports_check (j : Fin 5) (a : Fin 8) :
    let outside := univ \ univ.filter (fun x => A j x = a)
    let S := onEight A s j a
    (outside.image S).card = 14 ∧
      ∀ x ∈ outside, (S x).card = 4 ∧ (outside.filter fun y => S y = S x).card = 4 ∧
      ∀ y ∈ outside, Even (S x ∩ S y).card ∧ (A j x ≠ A j y → (S x ∩ S y).card = 2) := by
  intro outside S
  have f := tight_eight A s h
  have eq : S = fun x => components A s x (j,a) := funext (onEight_eq A s j a)
  simp only [eq]
  refine ⟨Four.fourteen f (j,a),?_⟩
  intro x hx
  have off : x ∉ line A (j,a) := (mem_sdiff.mp hx).2
  refine ⟨?_,Four.four_each f off,?_⟩
  · rw [f.toFlat.components_eq off,Four.size f off]
  · intro y hy
    have out : y ∉ line A (j,a) := (mem_sdiff.mp hy).2
    rw [f.toFlat.components_eq off,f.toFlat.components_eq out,← as_inter]
    exact ⟨Four.even f off out,Four.different_parallels f off out⟩

theorem parallel_blocks_check (j : Fin 5) (a b : Fin 8) (ne : a ≠ b) :
    ∃ U V : Finset (Fin 8 × Fin 8), (∀ x ∈ U, A j x = a) ∧ (∀ y ∈ V, A j y = b) ∧
      U.card = 4 ∧ V.card = 4 ∧ ∀ x, A j x = a → ∀ y, A j y = b →
      ((∀ k, A k y ≠ A k x) ↔ (x ∈ U ↔ y ∈ V)) := by
  obtain ⟨U,V,u,v,nu,nv,c⟩ := Four.blocks (tight_eight A s h) j ne
  exact ⟨U,V,fun _ e => mem_line.mp (u e),fun _ e => mem_line.mp (v e),nu,nv,
    fun x hx y hy => mem_far.symm.trans (c x (mem_line.mpr hx) y (mem_line.mpr hy))⟩

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.Four.split_two
#print axioms Nonclassical.Incidence.Four.phases
#print axioms Nonclassical.Incidence.Four.phase_connected

#print axioms Nonclassical.Incidence.Four.balanced
#print axioms Nonclassical.Incidence.Four.even
#print axioms Nonclassical.Incidence.Four.same_parallel
#print axioms Nonclassical.Incidence.Four.complementary
#print axioms Nonclassical.Incidence.Four.entire_class
#print axioms Nonclassical.Incidence.Four.four_each
#print axioms Nonclassical.Incidence.Four.fourteen

#print axioms Nonclassical.Incidence.Four.blocks

#print axioms Nonclassical.Signs.sign
#print axioms Nonclassical.Signs.dot
#print axioms Nonclassical.Signs.seven
#print axioms Nonclassical.Signs.two
#print axioms Nonclassical.Signs.fourteen
#print axioms Nonclassical.Incidence.Four.sign_bound

#print axioms Nonclassical.Checks.signs_check
#print axioms Nonclassical.Checks.onEight
#print axioms Nonclassical.Checks.onEight_eq
#print axioms Nonclassical.Checks.tight_eight
#print axioms Nonclassical.Checks.phases_check
#print axioms Nonclassical.Checks.supports_check
#print axioms Nonclassical.Checks.parallel_blocks_check
