module

public import Nonclassical.LineBlocks
public import Nonclassical.IncidenceSize

/-!
# Rays of a two-dimensional block

On each line the plane supplies a basis. Consequently the orthogonal
ray of a point in the plane occurs on all lines through it. Counting
occurrences bounds the number of rays without naming graph components.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l k : Line d n}
    {x y z w : Cell n} {U : Finset (Cell n)}

abbrev Ray (n : ℕ) := Submodule ℂ (Space n)

def raysOn (s : Square n) (S : Finset (Cell n)) : Finset (Ray n) := by
  classical
  exact S.image (fun z => ray (s z))

lemma mem_raysOn {S : Finset (Cell n)} {r : Ray n} :
    r ∈ raysOn s S ↔ ∃ z ∈ S, ray (s z) = r := by
  classical
  simp [raysOn]

lemma Completion.distinct_rays (h : Completion A s) (c : Collinear A z w) :
    ray (s z) ≠ ray (s w) := by
  intro eq
  have one := (mass_one_iff_ray h.unit z w).mpr eq
  exact mass_ne.mp (one.trans_ne one_ne_zero) (h.orthogonal c)

lemma Completion.self_component (h : Completion A s) (hx : x ∈ line A l) :
    x ∈ components A s x l :=
  mem_components.mpr ⟨hx,((mass_one_iff_ray h.unit x x).mpr rfl).trans_ne one_ne_zero⟩

lemma Completion.reference (h : Completion A s) (hx : x ∈ line A l) :
    components A s x l = {x} := by
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    by_contra ne
    exact mass_ne.mp (mem_components.mp hy).2
      (h.orthogonal (collinear (mem_components.mp hy).1 hx ne))
  · rintro rfl
    exact h.self_component hx

lemma components_congr (eq : ray (s z) = ray (s w)) (A : Table d n) (l : Line d n) :
    components A s z l = components A s w l := by
  obtain ⟨c,nz,hw⟩ := (ray_eq_iff _ _).mp eq
  ext u
  rw [mem_components,mem_components,mass_ne,mass_ne,hw,inner_smul_right,
    mul_ne_zero_iff,and_iff_right nz]

theorem Matching.inside_card (m : Matching A s l) (h : Completion A s) (x : Cell n) :
    (inside s (block A s l x)).card = n * (block A s l x).card := by
  let S := inside s (block A s l x)
  have size (a : Fin n) : (S.filter (fun z => A l.1 z = a)).card = (block A s l x).card := by
    have eq : S.filter (fun z => A l.1 z = a) = line A (l.1,a) ∩ S := by
      ext z
      rw [mem_filter,mem_inter,mem_line,and_comm]
    rw [eq]
    exact m.slice_card h x _
  have split := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := A l.1)
    (fun _ _ => mem_univ _)
  rw [sum_const_nat (fun a _ => size a),card_univ,Fintype.card_fin] at split
  exact split

/-- Through any point in a plane, every incident line has a second point
in the plane. All such second points have the same ray. -/
theorem Matching.orthogonal_ray (m : Matching A s l) (h : Completion A s)
    (size : (block A s l x).card = 2) (hw : w ∈ inside s (block A s l x))
    (wk : w ∈ line A k) :
    ∃ z ∈ line A k ∩ inside s (block A s l x), w ≠ z ∧
      ∀ y ∈ inside s (block A s l x), inner ℂ (s w) (s y) = 0 →
        ray (s z) = ray (s y) := by
  let S := line A k ∩ inside s (block A s l x)
  have card : S.card = 2 := (m.slice_card h x k).trans size
  have win : w ∈ S := mem_inter.mpr ⟨wk,hw⟩
  obtain ⟨z,hz,zw⟩ := exists_mem_ne (by rw [card]; decide : 1 < S.card) w
  have pair : ({w,z} : Finset (Cell n)) = S :=
    eq_of_subset_of_card_le (insert_subset win (singleton_subset_iff.mpr hz))
      (by rw [card,card_pair zw.symm])
  refine ⟨z,hz,zw.symm,?_⟩
  intro y hy orth
  have inSpan : s y ∈ face s S := by
    rw [show face s S = _ from m.slice_span h x k]
    exact mem_inside.mp hy
  have sub := (h.face_iff (inter_subset_left : S ⊆ line A k)).mp inSpan
  have only (a) (ha : a ∈ components A s y k) : a = z := by
    have mem : a ∈ S := sub ha
    rw [← pair,mem_insert,mem_singleton] at mem
    rcases mem with rfl | eq
    · exact (mass_ne.mp (mem_components.mp ha).2 orth).elim
    · exact eq
  obtain ⟨a,ha⟩ := h.components_nonempty y k
  exact h.ray_of_only ((only a ha) ▸ ha) only

open scoped Classical in
/-- Each ray present in a plane occurs at least d times. -/
theorem Matching.ray_lower (m : Matching A s l) (h : Completion A s) (oa : IsOA A)
    (size : (block A s l x).card = 2) {r : Ray n} (hr : r ∈ raysOn s (inside s (block A s l x))) :
    d ≤ ((inside s (block A s l x)).filter (fun z => ray (s z) = r)).card := by
  classical
  obtain ⟨z,hz,rfl⟩ := mem_raysOn.mp hr
  let k := (l.1,A l.1 z)
  have zk : z ∈ line A k := mem_line.mpr rfl
  obtain ⟨w,hw,zw,_⟩ := m.orthogonal_ray h size hz zk
  have orth := h.orthogonal (collinear (mem_inter.mp hw).1 zk zw.symm)
  have pick (j : Fin d) : ∃ a ∈ inside s (block A s l x),
      A j a = A j w ∧ w ≠ a ∧ ray (s a) = ray (s z) := by
    obtain ⟨a,ha,wa,all⟩ := m.orthogonal_ray h size (mem_inter.mp hw).2
      (show w ∈ line A (j,A j w) from mem_line.mpr rfl)
    exact ⟨a,(mem_inter.mp ha).2,mem_line.mp (mem_inter.mp ha).1,wa,all z hz orth⟩
  choose f hf label diff rayEq using pick
  conv_lhs => rw [← Fintype.card_fin d,← card_univ]
  apply card_le_card_of_injOn f
  · exact fun j _ => mem_filter.mpr ⟨hf j,rayEq j⟩
  · intro j _ i _ eq
    by_contra ne
    exact diff j (oa.eq_of_two ne (label j).symm (by rw [eq,label i]))

/-- Counting by rays in a single plane gives d times their number at
most 2n. At d = 4 and n = 8 this is four rays. -/
theorem Matching.ray_bound (m : Matching A s l) (h : Completion A s) (oa : IsOA A)
    (size : (block A s l x).card = 2) :
    (raysOn s (inside s (block A s l x))).card * d ≤ n * 2 := by
  classical
  let S := inside s (block A s l x)
  let R := raysOn s S
  have split := card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun z => ray (s z)) (↑S : Set (Cell n)) (↑R : Set (Ray n)) from
      fun z hz => mem_raysOn.mpr ⟨z,hz,rfl⟩)
  calc
    _ = ∑ _r ∈ R, d := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ S.card := by
      rw [split]
      exact sum_le_sum (fun _ hr => m.ray_lower h oa size hr)
    _ = _ := (m.inside_card h x).trans (by rw [size])

end Nonclassical.Incidence
