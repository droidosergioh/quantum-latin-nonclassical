module

public import Nonclassical.KernelSupport

/-!
# Matching of two-component supports

In transitions between arbitrary line bases, a genuine two-component
row is part of a full 2 by 2 block if all supports are sparse. Across
different transitions, two used pairs cannot share just one vertex.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l k : Line d n}
    {x y u z w : Cell n}

/-- An actual two-point use, with the point being expanded unrecorded.
The definition also makes sense before a bound on support size. -/
def Mates (A : Table d n) (s : Square n) (l : Line d n) (x y : Cell n) : Prop :=
  x ≠ y ∧ ∃ z, x ∈ components A s z l ∧ y ∈ components A s z l

def Matching (A : Table d n) (s : Square n) (l : Line d n) : Prop :=
  ∀ x y u, Mates A s l x y → Mates A s l x u → y = u

lemma Mates.symm (h : Mates A s l x y) : Mates A s l y x := by
  obtain ⟨ne,z,hx,hy⟩ := h
  exact ⟨ne.symm,z,hy,hx⟩

lemma Mates.on_line (h : Mates A s l x y) : x ∈ line A l ∧ y ∈ line A l := by
  obtain ⟨_,_,hx,hy⟩ := h
  exact ⟨(mem_components.mp hx).1,(mem_components.mp hy).1⟩

lemma reverse_component (hx : x ∈ components A s z l) (hz : z ∈ line A k) :
    z ∈ components A s x k :=
  mem_components.mpr ⟨hz,(mass_symm s z x).trans_ne (mem_components.mp hx).2⟩

lemma cross_on_line (hx : x ∈ line A l) :
    crossTerm s z w x ≠ 0 ↔ x ∈ components A s z l ∧ x ∈ components A s w l := by
  rw [crossTerm_ne,mem_components,mem_components,mass_symm s z x,mass_symm s w x]
  simp [hx]

lemma common_of_hit (h : Completion A s) (hit : mass s z w ≠ 0) (l : Line d n) :
    ∃ x ∈ components A s z l, x ∈ components A s w l := by
  obtain ⟨x,hx,ne⟩ := exists_ne_zero_of_sum_ne_zero
    ((h.sum_cross_line z w l).trans_ne (mass_ne.mp hit))
  exact ⟨x,(cross_on_line hx).mp ne⟩

/-- A unique common coordinate supplies a nonzero inner product. -/
lemma hit_of_unique (h : Completion A s) (hx : x ∈ components A s z l)
    (hx' : x ∈ components A s w l)
    (unique : ∀ a ∈ components A s z l, a ∈ components A s w l → a = x) :
    mass s z w ≠ 0 := by
  have lineX := (mem_components.mp hx).1
  apply mass_ne.mpr
  rw [← h.sum_cross_line z w l,sum_eq_single_of_mem x lineX]
  · exact (cross_on_line lineX).mpr ⟨hx,hx'⟩
  · intro a ha ne
    by_contra hn
    obtain ⟨az,aw⟩ := (cross_on_line ha).mp hn
    exact ne (unique a az aw)

lemma Sparse.only_pair (small : Sparse A s) (hx : x ∈ components A s z l)
    (hy : y ∈ components A s z l) (ne : x ≠ y) {a : Cell n}
    (ha : a ∈ components A s z l) : a = x ∨ a = y := by
  by_contra! diff
  exact (not_lt_of_ge (small z l)) (two_lt_card.mpr
    ⟨a,ha,x,hx,y,hy,diff.1,diff.2,ne⟩)

/-- The partner in any line through a vector using exactly two coordinates. -/
theorem two_block (h : Completion A s) (small : Sparse A s) (hz : z ∈ line A k)
    (hx : x ∈ components A s z l) (hy : y ∈ components A s z l) (ne : x ≠ y) :
    ∃ w ∈ line A k, z ≠ w ∧ x ∈ components A s w l ∧ y ∈ components A s w l := by
  have diff := h.different_of_other hx hy ne
  obtain ⟨w,hw,zw⟩ := h.other_of_different (reverse_component hx hz) diff.symm
  have wk := (mem_components.mp hw).1
  have xw := reverse_component hw (mem_components.mp hx).1
  refine ⟨w,wk,zw,xw,?_⟩
  by_contra miss
  have hit := hit_of_unique h hx xw (by
    intro a az aw
    rcases small.only_pair hx hy ne az with eq | rfl
    · exact eq
    · exact (miss aw).elim)
  exact mass_ne.mp hit (h.orthogonal (collinear hz wk zw))

lemma hit_of_crossing (h : Completion A s) (small : Sparse A s)
    (xz : x ∈ components A s z l) (yz : y ∈ components A s z l)
    (xw : x ∈ components A s w l) (uw : u ∈ components A s w l)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) : mass s z w ≠ 0 := by
  apply hit_of_unique h xz xw
  intro a az aw
  rcases small.only_pair xz yz xy az with eq | rfl
  · exact eq
  · exact (small.only_pair xw uw xu aw).resolve_right yu

/-- If all line transitions are sparse, the pairs used in a fixed
reference basis form one matching throughout the array. -/
theorem Sparse.matching (small : Sparse A s) (h : Completion A s) (l : Line d n) :
    Matching A s l := by
  rintro x y u ⟨xy,z,xz,yz⟩ ⟨xu,v,xv,uv⟩
  by_contra yu
  let k := (l.1,A l.1 z)
  have hz : z ∈ line A k := mem_line.mpr rfl
  obtain ⟨w,hw,zw,xw,yw⟩ := two_block h small hz xz yz xy
  have zv := mem_components.mpr (show z ∈ line A k ∧ mass s z v ≠ 0 from
    ⟨hz,hit_of_crossing h small xz yz xv uv xy xu yu⟩)
  have wv := mem_components.mpr (show w ∈ line A k ∧ mass s w v ≠ 0 from
    ⟨hw,hit_of_crossing h small xw yw xv uv xy xu yu⟩)
  obtain ⟨a,au,av⟩ := common_of_hit h (mem_components.mp uv).2 k
  have ua := reverse_component au (mem_components.mp uv).1
  rcases small.only_pair zv wv zw av with rfl | rfl
  · exact (small.only_pair xz yz xy ua).elim xu.symm (Ne.symm yu)
  · exact (small.only_pair xw yw xy ua).elim xu.symm (Ne.symm yu)

end Nonclassical.Incidence
