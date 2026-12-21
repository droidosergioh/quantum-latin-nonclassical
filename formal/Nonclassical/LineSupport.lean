module

public import Nonclassical.Incidence

/-!
# Components in an arbitrary line basis

A single nonzero component characterizes equality of rays. Two nonzero
components give distinct, nonorthogonal rays between each chosen basis
point and the vector being expanded.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset

variable {d n : ℕ} {A : Table d n} {s : Square n} {x y z : Cell n} {l : Line d n}

def components (A : Table d n) (s : Square n) (z : Cell n) (l : Line d n) :
    Finset (Cell n) := by
  classical
  exact (line A l).filter (fun x => mass s x z ≠ 0)

lemma mem_components : x ∈ components A s z l ↔ x ∈ line A l ∧ mass s x z ≠ 0 := by
  classical
  exact mem_filter

lemma cross_of_components (hx : x ∈ components A s z l) (hy : y ∈ components A s z l) :
    crossTerm s x y z ≠ 0 :=
  crossTerm_ne.mpr ⟨(mem_components.mp hx).2,(mem_components.mp hy).2⟩

lemma collinear_of_components (hx : x ∈ components A s z l) (hy : y ∈ components A s z l)
    (ne : x ≠ y) : Collinear A x y :=
  collinear (mem_components.mp hx).1 (mem_components.mp hy).1 ne

/-- All vectors use the rays of a single orthonormal basis. This property
is independent of the order of the points and the choice of grid. -/
def Based (s : Square n) : Prop :=
  ∃ b : Basis n, ∀ z, ∃ i, ray (s z) = ray (b i)

/-- On the original grid this is classicality with Latin symbols and unit phases. -/
theorem based_iff_classical (hs : IsSquare s) : Based s ↔ IsClassical s := by
  constructor
  · rintro ⟨b,hb⟩
    choose L e using hb
    have bij (r : Fin n) : Function.Bijective (fun c => L (r,c)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
      intro c k eq
      by_contra ne
      apply hs.inner_ne_of_ray_eq
        (show ray (s (r,c)) = ray (s (r,k)) by rw [e,e,show L (r,c) = L (r,k) from eq])
      exact hs.along_row (fun he => ne (congrArg Prod.snd he)) rfl
    apply (classical_iff hs).mpr
    rw [nonclassical_iff_missing]
    rintro ⟨x,r,miss⟩
    obtain ⟨c,hc⟩ := (bij r).surjective (L x)
    exact miss c (by rw [e,e,show L (r,c) = L x from hc])
  · rintro ⟨b,L,a,h⟩
    exact ⟨b,fun z => ⟨L z,h.ray_eq z⟩⟩

namespace Completion
variable (h : Completion A s)
include h

theorem fiber_card (l : Line d n) : Fintype.card (Fiber A l) = n := by
  obtain ⟨b,_⟩ := h.basis l
  simpa [Space] using (Module.finrank_eq_card_basis b.toBasis).symm

theorem sum_components (z : Cell n) (l : Line d n) :
    ∑ x ∈ components A s z l, mass s x z = 1 := by
  classical
  obtain ⟨b,hb⟩ := h.basis l
  have e := b.sum_sq_norm_inner_right (s z)
  rw [hb,h.unit,one_pow] at e
  rw [components,sum_filter_of_ne (fun _ _ hn => hn),
    sum_subtype (line A l) (fun _ => mem_line)]
  exact e

theorem components_nonempty (z : Cell n) (l : Line d n) :
    (components A s z l).Nonempty := by
  obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero ((h.sum_components z l).trans_ne one_ne_zero)
  exact ⟨x,hx⟩

lemma ray_of_only (hx : x ∈ components A s z l)
    (only : ∀ y ∈ components A s z l, y = x) : ray (s x) = ray (s z) := by
  have e := h.sum_components z l
  rw [sum_eq_single_of_mem x hx (fun y hy ne => False.elim (ne (only y hy)))] at e
  exact (mass_one_iff_ray h.unit x z).mp e

lemma other_of_different (hx : x ∈ components A s z l) (diff : ray (s x) ≠ ray (s z)) :
    ∃ y ∈ components A s z l, x ≠ y := by
  by_contra! only
  exact diff (h.ray_of_only hx (fun y hy => (only y hy).symm))

lemma different_of_other (hx : x ∈ components A s z l) (hy : y ∈ components A s z l)
    (ne : x ≠ y) : ray (s x) ≠ ray (s z) := by
  intro eq
  have e := h.sum_components z l
  have low := sum_le_sum_of_subset_of_nonneg
    (show ({x,y} : Finset (Cell n)) ⊆ components A s z l from
      insert_subset hx (singleton_subset_iff.mpr hy)) (fun w _ _ => mass_nonneg s w z)
  rw [sum_pair ne,(mass_one_iff_ray h.unit x z).mpr eq,e] at low
  exact (mem_components.mp hy).2 (le_antisymm (by linarith) (mass_nonneg s y z))

/-- If all expansions on one fixed line are singletons then the entire
completion uses its basis up to phases. -/
theorem based_of_sparse (small : ∀ z, (components A s z l).card ≤ 1) : Based s := by
  obtain ⟨b,hb⟩ := h.basis l
  let e := Fintype.equivFinOfCardEq (h.fiber_card l)
  refine ⟨b.reindex e,fun z => ?_⟩
  obtain ⟨x,hx⟩ := h.components_nonempty z l
  let w : Fiber A l := ⟨x,mem_line.mp (mem_components.mp hx).1⟩
  refine ⟨e w,?_⟩
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,hb]
  exact (h.ray_of_only hx (fun y hy => card_le_one.mp (small z) y hy x hx)).symm

/-- A based completion gives a genuine additional Latin coordinate on
every parallel class, up to arbitrary unit phases. -/
theorem realize (hb : Based s) :
    ∃ (b : Basis n) (L : Symbols n) (a : Cell n → ℂ),
      (∀ l, Function.Bijective (fun w : Fiber A l => L w.val)) ∧
      (∀ z, ‖a z‖ = 1) ∧ ∀ z, s z = a z • b (L z) := by
  obtain ⟨b,he⟩ := hb
  choose L hL using he
  have scalars (z) : ∃ c : ℂ, s z = c • b (L z) := by
    obtain ⟨c,_,e⟩ := (ray_eq_iff _ _).mp (hL z).symm
    exact ⟨c,e⟩
  choose a ha using scalars
  refine ⟨b,L,a,?_,?_,ha⟩
  · intro l
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_,(h.fiber_card l).trans (Fintype.card_fin n).symm⟩
    intro x y heq
    apply Subtype.ext
    by_contra ne
    have orth := h.orthogonal (show Collinear A x.val y.val from
      ⟨ne,l.1,x.property.trans y.property.symm⟩)
    have one := (mass_one_iff_ray h.unit x.val y.val).mpr
      (by rw [hL,hL,show L x.val = L y.val from heq])
    exact mass_ne.mp (one.trans_ne one_ne_zero) orth
  · intro z
    have unit := h.unit z
    rw [ha z,norm_smul,b.orthonormal.norm_eq_one,mul_one] at unit
    exact unit

end Completion

end Nonclassical.Incidence
