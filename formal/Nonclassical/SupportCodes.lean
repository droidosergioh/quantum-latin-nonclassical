module

public import Nonclassical.PlaneRays

/-!
# Labeling a sparse completion by transversals

When n ≤ 2d, at most two new rays use any given pair of reference
coordinates. Assign these rays injectively to the two coordinates.
Equal labels on a line would then force equal rays.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l : Line d n}
    {x y z w : Cell n} {U : Finset (Cell n)}

def raysFor (A : Table d n) (s : Square n) (l : Line d n) (U : Finset (Cell n)) :
    Finset (Ray n) :=
  raysOn s (univ.filter (fun z => components A s z l = U))

lemma mem_raysFor {r : Ray n} :
    r ∈ raysFor A s l U ↔ ∃ z, components A s z l = U ∧ ray (s z) = r := by
  simp [raysFor,mem_raysOn]

lemma Matching.whole_block (m : Matching A s l) (hx : x ∈ components A s z l)
    (many : 1 < (components A s z l).card) : components A s z l = block A s l x := by
  apply eq_of_subset_of_card_le (components_sub_block hx)
  rcases m.size (mem_components.mp hx).1 with e | e <;> omega

theorem Matching.raysFor_le (m : Matching A s l) (h : Completion A s)
    (oa : IsOA A) (nd : n ≤ 2*d) (U : Finset (Cell n)) :
    (raysFor A s l U).card ≤ U.card := by
  classical
  by_cases nz : (raysFor A s l U).Nonempty
  · obtain ⟨r,hr⟩ := nz
    obtain ⟨z,rfl,rfl⟩ := mem_raysFor.mp hr
    obtain ⟨x,hx⟩ := h.components_nonempty z l
    have xl := (mem_components.mp hx).1
    by_cases many : 1 < (components A s z l).card
    · have eq := m.whole_block hx many
      rw [eq] at many
      have size : (block A s l x).card = 2 := (m.size xl).resolve_left (by omega)
      have dim := m.ray_bound h oa size
      have pos : 0 < d := Nat.zero_lt_of_lt l.1.isLt
      have atMost : (raysOn s (inside s (block A s l x))).card ≤ 4 := by
        apply Nat.le_of_mul_le_mul_right _ pos
        exact dim.trans (by omega)
      have base : (raysOn s (block A s l x)).card = 2 := by
        rw [raysOn,card_image_of_injOn,size]
        intro u hu v hv e
        by_contra ne
        exact h.distinct_rays (collinear (block_sub hu) (block_sub hv) ne) e
      have dis : Disjoint (raysOn s (block A s l x)) (raysFor A s l (block A s l x)) := by
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨u,hu,rfl⟩ := mem_raysOn.mp ha
        obtain ⟨v,hv,he⟩ := mem_raysFor.mp hb
        have impossible := components_congr he A l
        rw [hv,h.reference (block_sub hu)] at impossible
        rw [impossible,card_singleton] at size
        omega
      have sub : raysOn s (block A s l x) ∪ raysFor A s l (block A s l x) ⊆
          raysOn s (inside s (block A s l x)) := by
        intro a ha
        rcases mem_union.mp ha with base | extra
        · obtain ⟨u,hu,rfl⟩ := mem_raysOn.mp base
          exact mem_raysOn.mpr ⟨u,mem_inside.mpr (generator_mem _ hu),rfl⟩
        · obtain ⟨v,hv,rfl⟩ := mem_raysFor.mp extra
          exact mem_raysOn.mpr ⟨v,mem_inside.mpr (h.face_mem_of_components hv.subset),rfl⟩
      have total := (card_le_card sub).trans atMost
      rw [card_union_of_disjoint dis,base] at total
      rw [eq,size]
      omega
    · have single : components A s z l = {x} := by
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
          (by rw [card_singleton]; omega)).symm
      rw [single,card_singleton]
      have sub : raysFor A s l {x} ⊆ {ray (s x)} := by
        intro a ha
        obtain ⟨u,hu,rfl⟩ := mem_raysFor.mp ha
        apply mem_singleton.mpr
        symm
        exact h.ray_of_only (by rw [hu]; simp)
          (fun y hy => mem_singleton.mp (hu ▸ hy))
      exact (card_le_card sub).trans_eq (card_singleton _)
  · rw [not_nonempty_iff_eq_empty.mp nz,card_empty]
    exact Nat.zero_le _

/-- A point is labeled by one of its nonzero coordinates. Among points
with identical support this labels their rays injectively. -/
structure Labeling (A : Table d n) (s : Square n) (l : Line d n) (f : Cell n → Cell n) : Prop where
  mem : ∀ z, f z ∈ components A s z l
  same : ∀ z w, components A s z l = components A s w l →
    (f z = f w ↔ ray (s z) = ray (s w))

theorem Matching.labeling (m : Matching A s l) (h : Completion A s)
    (oa : IsOA A) (nd : n ≤ 2*d) : ∃ f, Labeling A s l f := by
  classical
  have pick (U : Finset (Cell n)) : Nonempty (↥(raysFor A s l U) ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_coe]
      exact m.raysFor_le h oa nd U)
  let e (U) := Classical.choice (pick U)
  let lab (U : Finset (Cell n)) (z : Cell n) (hz : components A s z l = U) :=
    e U ⟨ray (s z),mem_raysFor.mpr ⟨z,hz,rfl⟩⟩
  let f (z) := (lab (components A s z l) z rfl).val
  have freeze (U : Finset (Cell n)) (z : Cell n) (hz : components A s z l = U) :
      f z = (lab U z hz).val := by subst U; rfl
  refine ⟨f,fun z => (lab _ z rfl).property,?_⟩
  intro z w eq
  rw [freeze _ z eq,freeze _ w rfl]
  exact ⟨fun he => congrArg Subtype.val ((e _).injective (Subtype.ext he)),
    fun he => congrArg Subtype.val (congrArg (e _) (Subtype.ext he))⟩

variable {f : Cell n → Cell n}

namespace Labeling
variable (lab : Labeling A s l f)
include lab

lemma on_line (z : Cell n) : f z ∈ line A l := (mem_components.mp (lab.mem z)).1

lemma reference (h : Completion A s) (hx : x ∈ line A l) : f x = x := by
  have e := lab.mem x
  rw [h.reference hx,mem_singleton] at e
  exact e

lemma latin (h : Completion A s) (small : Sparse A s) (c : Collinear A z w) :
    f z ≠ f w := by
  intro eq
  have xz := lab.mem z
  have xw : f z ∈ components A s w l := eq.symm ▸ lab.mem w
  have second : ∃ y ∈ components A s z l, y ∈ components A s w l ∧ f z ≠ y := by
    by_contra! none
    have hit := hit_of_unique h xz xw (fun a az aw => (none a az aw).symm)
    exact mass_ne.mp hit (h.orthogonal c)
  obtain ⟨y,yz,yw,diff⟩ := second
  have same : components A s z l = components A s w l := by
    ext a
    constructor
    · intro az
      rcases small.only_pair xz yz diff az with rfl | rfl
      · exact xw
      · exact yw
    · intro aw
      rcases small.only_pair xw yw diff aw with rfl | rfl
      · exact xz
      · exact yz
  exact h.distinct_rays c ((lab.same z w same).mp eq)

theorem bijective (h : Completion A s) (small : Sparse A s) (k : Line d n) :
    Function.Bijective (fun z : Fiber A k => (⟨f z.val,mem_line.mp (lab.on_line z.val)⟩ :
      Fiber A l)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [h.fiber_card,h.fiber_card]⟩
  intro z w eq
  apply Subtype.ext
  by_contra ne
  exact lab.latin h small (collinear (mem_line.mpr z.property) (mem_line.mpr w.property) ne)
    (congrArg Subtype.val eq)

end Labeling

end Nonclassical.Incidence
