module

public import Nonclassical.SparsePairs
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Orthogonal planes and axes of a sparse completion

The blocks of a matching on a single reference basis give actual complex
subspaces. Every line supplies exactly the dimension of each subspace
in basis vectors. This also proves the one-line shortcut of sec:sw.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l k : Line d n}
    {x y u z w : Cell n} {U V : Finset (Cell n)}

def face (s : Square n) (U : Finset (Cell n)) : Submodule ℂ (Space n) :=
  Submodule.span ℂ (Set.range (fun x : ↥U => s x.val))

def inside (s : Square n) (U : Finset (Cell n)) : Finset (Cell n) := by
  classical
  exact univ.filter (fun z => s z ∈ face s U)

lemma mem_inside : z ∈ inside s U ↔ s z ∈ face s U := by
  classical
  simp [inside]

lemma generator_mem (s : Square n) (hx : x ∈ U) : s x ∈ face s U :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)

lemma face_le {W : Submodule ℂ (Space n)} (h : ∀ x ∈ U, s x ∈ W) : face s U ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h _ x.property

namespace Completion
variable (h : Completion A s)
include h

theorem face_dimension (sub : U ⊆ line A l) :
    Module.finrank ℂ (face s U) = U.card := by
  have on : Orthonormal ℂ (fun x : ↥U => s x.val) := by
    refine ⟨fun x => h.unit _,?_⟩
    intro x y ne
    exact h.orthogonal (collinear (sub x.property) (sub y.property) (mt Subtype.ext ne))
  have card := linearIndependent_iff_card_eq_finrank_span.mp on.linearIndependent
  rw [Fintype.card_coe] at card
  exact card.symm

lemma face_mem_of_components (sub : components A s z l ⊆ U) : s z ∈ face s U := by
  obtain ⟨b,hb⟩ := h.basis l
  have sum := b.sum_repr (s z)
  rw [← sum]
  apply Submodule.sum_mem
  intro i _
  rw [b.repr_apply_apply,hb]
  by_cases zero : inner ℂ (s i.val) (s z) = 0
  · simp [zero]
  · have hi : i.val ∈ components A s z l :=
      mem_components.mpr ⟨mem_line.mpr i.property,mass_ne.mpr zero⟩
    exact Submodule.smul_mem _ _ (generator_mem _ (sub hi))

lemma orthogonal_face (sub : U ⊆ line A l) (hx : x ∈ line A l) (out : x ∉ U) :
    face s U ≤ (ray (s x))ᗮ := by
  apply face_le
  intro y hy
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  exact h.orthogonal (collinear hx (sub hy) (fun eq => out (eq.symm ▸ hy)))

theorem face_iff (sub : U ⊆ line A l) : s z ∈ face s U ↔ components A s z l ⊆ U := by
  refine ⟨fun hz x hx => ?_,h.face_mem_of_components⟩
  by_contra out
  have orth := h.orthogonal_face sub (mem_components.mp hx).1 out hz
  exact mass_ne.mp (mem_components.mp hx).2
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp orth)

theorem disjoint_faces (sub : U ⊆ line A l) (sub' : V ⊆ line A l) (dis : Disjoint U V) :
    face s U ≤ (face s V)ᗮ := by
  apply face_le
  intro x hx
  rw [Submodule.mem_orthogonal']
  intro y hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (h.orthogonal_face sub' (sub hx) (disjoint_left.mp dis hx) hy)

end Completion

/-- Block containing x on the reference line. It is an axis when x
has no mate and a plane when it has a mate. -/
def block (A : Table d n) (s : Square n) (l : Line d n) (x : Cell n) : Finset (Cell n) := by
  classical
  exact (line A l).filter (fun y => x = y ∨ Mates A s l x y)

lemma mem_block : y ∈ block A s l x ↔ y ∈ line A l ∧ (x = y ∨ Mates A s l x y) := by
  classical
  exact mem_filter

lemma block_sub : block A s l x ⊆ line A l := fun _ h => (mem_block.mp h).1

lemma self_block (hx : x ∈ line A l) : x ∈ block A s l x :=
  mem_block.mpr ⟨hx,Or.inl rfl⟩

lemma components_sub_block (hx : x ∈ components A s z l) :
    components A s z l ⊆ block A s l x := by
  intro y hy
  refine mem_block.mpr ⟨(mem_components.mp hy).1,?_⟩
  by_cases eq : x = y
  · exact Or.inl eq
  · exact Or.inr ⟨eq,z,hx,hy⟩

namespace Matching
variable (m : Matching A s l)
include m

theorem size (hx : x ∈ line A l) : (block A s l x).card = 1 ∨ (block A s l x).card = 2 := by
  have pos := card_pos.mpr (show (block A s l x).Nonempty from ⟨x,self_block hx⟩)
  have le : ((block A s l x).erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy u hu
    obtain ⟨yx,yb⟩ := mem_erase.mp hy
    obtain ⟨ux,ub⟩ := mem_erase.mp hu
    exact m x y u ((mem_block.mp yb).2.resolve_left yx.symm)
      ((mem_block.mp ub).2.resolve_left ux.symm)
  rw [card_erase_of_mem (self_block hx)] at le
  omega

lemma subset_of_mem (hy : y ∈ block A s l x) : block A s l y ⊆ block A s l x := by
  intro u hu
  obtain ⟨_,rfl | xy⟩ := mem_block.mp hy
  · exact hu
  obtain ⟨_,rfl | yu⟩ := mem_block.mp hu
  · exact hy
  · rw [← m y x u xy.symm yu]
    exact self_block xy.on_line.1

theorem equal (hx : x ∈ line A l) (hy : y ∈ block A s l x) :
    block A s l y = block A s l x := by
  apply Subset.antisymm (m.subset_of_mem hy)
  exact m.subset_of_mem (mem_block.mpr
    ⟨hx,(mem_block.mp hy).2.imp Eq.symm Mates.symm⟩)

theorem equal_or_disjoint (hx : x ∈ line A l) (hy : y ∈ line A l) :
    block A s l x = block A s l y ∨ Disjoint (block A s l x) (block A s l y) := by
  by_cases dis : Disjoint (block A s l x) (block A s l y)
  · exact Or.inr dis
  obtain ⟨z,zx,zy⟩ := not_disjoint_iff.mp dis
  exact Or.inl ((m.equal hx zx).symm.trans (m.equal hy zy))

/-- Nonorthogonality cannot cross blocks. -/
lemma inside_of_hit (h : Completion A s) (hz : z ∈ inside s (block A s l x))
    (hit : mass s w z ≠ 0) : w ∈ inside s (block A s l x) := by
  obtain ⟨a,aw,az⟩ := common_of_hit h hit l
  have ax := (h.face_iff block_sub).mp (mem_inside.mp hz) az
  exact mem_inside.mpr (h.face_mem_of_components
    (Subset.trans (components_sub_block aw) (m.subset_of_mem ax)))

lemma slice_span (h : Completion A s) (x : Cell n) (k : Line d n) :
    face s (line A k ∩ inside s (block A s l x)) = face s (block A s l x) := by
  apply le_antisymm
  · exact face_le (fun _ hz => mem_inside.mp (mem_inter.mp hz).2)
  · apply face_le
    intro y hy
    apply h.face_mem_of_components (l := k)
    intro w hw
    exact mem_inter.mpr ⟨(mem_components.mp hw).1,
      m.inside_of_hit h (mem_inside.mpr (generator_mem s hy)) (mem_components.mp hw).2⟩

/-- Each line contains exactly one point per axis and two per plane. -/
theorem slice_card (h : Completion A s) (x : Cell n) (k : Line d n) :
    (line A k ∩ inside s (block A s l x)).card = (block A s l x).card := by
  rw [← h.face_dimension (inter_subset_left : line A k ∩ inside s (block A s l x) ⊆ line A k),
    m.slice_span h,h.face_dimension block_sub]

theorem sparse (h : Completion A s) : Sparse A s := by
  intro z k
  obtain ⟨x,hx⟩ := h.components_nonempty z l
  have member : z ∈ inside s (block A s l x) :=
    mem_inside.mpr (h.face_mem_of_components (components_sub_block hx))
  have sub : components A s z k ⊆ line A k ∩ inside s (block A s l x) :=
    fun _ hw => mem_inter.mpr ⟨(mem_components.mp hw).1,
      m.inside_of_hit h member (mem_components.mp hw).2⟩
  apply (card_le_card sub).trans
  rw [m.slice_card h]
  rcases m.size (mem_components.mp hx).1 with e | e <;> omega

end Matching

/-- One reference line with matched co-occurrences is exactly as strong
as the two-component bound on every line. -/
theorem matching_iff_sparse (h : Completion A s) (l : Line d n) :
    Matching A s l ↔ Sparse A s :=
  ⟨fun m => m.sparse h,fun small => small.matching h l⟩

end Nonclassical.Incidence
