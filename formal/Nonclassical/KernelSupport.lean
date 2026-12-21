module

public import Nonclassical.Pruning
public import Nonclassical.Species

/-!
# Kernel support and soundness of the pruning test in sec:sw

The complex kernel is the semantic test. Any overestimate of its possible
positions on collinear pairs is safe for the implication to sparsity.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n k : ℕ} {A A' : Table d n} {s : Square n} {C : Test n}
    {E : Edges n} {z x y : Cell n} {l : Line d n}

def Live {I J : Type*} [Fintype J] {K : Type*} [Ring K] (M : Matrix I J K) (j : J) : Prop :=
  ∃ v, M.mulVec v = 0 ∧ v j ≠ 0

/-- The predicate C_z(x,y). The column needs to exist as well as being
nonzero in some vector in the kernel. -/
def Possible (K : Type) [Ring K] (A : Table d n) : Test n :=
  fun z x y => ∃ hz : z ∈ B A x y, Live (over K A x y) ⟨z,hz⟩

def Sound (A : Table d n) (C : Test n) : Prop :=
  ∀ z x y, Collinear A x y → Possible ℂ A z x y → C z x y

lemma possible_sound (A : Table d n) : Sound A (Possible ℂ A) := fun _ _ _ _ h => h

lemma possible_of_components (h : Completion A s) (hx : x ∈ components A s z l)
    (hy : y ∈ components A s z l) (ne : x ≠ y) : Possible ℂ A z x y := by
  have c := collinear_of_components hx hy ne
  have hit := cross_of_components hx hy
  exact ⟨h.cross_mem c hit,_,(l_inc h c).2,hit⟩

/-- The actual pairs of different, nonorthogonal rays. Proportional
vectors at distinct points never force an edge here. -/
def actual (s : Square n) : Edges n := by
  classical
  let R (z x : Cell n) := mass s x z ≠ 0 ∧ ray (s x) ≠ ray (s z)
  have sym : ∀ z x, R z x = R x z := by
    intro z x
    unfold R
    rw [mass_symm s x z,ne_comm (a := ray (s x))]
  exact univ.filter (Sym2.lift ⟨R,sym⟩)

lemma mem_actual : Sym2.mk z x ∈ actual s ↔ mass s x z ≠ 0 ∧ ray (s x) ≠ ray (s z) := by
  classical
  rw [actual,mem_filter]
  exact and_iff_right (mem_univ _)

theorem actual_initial (h : Completion A s) : actual s ⊆ initial A := by
  intro q
  induction q using Sym2.ind with
  | mk z x =>
    intro hq
    obtain ⟨hit,diff⟩ := mem_actual.mp hq
    exact mem_initial.mpr (h.far_of_hit (fun eq => diff (congrArg (fun w => ray (s w)) eq)) hit)

lemma actual_of_other (h : Completion A s) (hx : x ∈ components A s z l)
    (hy : y ∈ components A s z l) (ne : x ≠ y) : Sym2.mk z x ∈ actual s :=
  mem_actual.mpr ⟨(mem_components.mp hx).2,h.different_of_other hx hy ne⟩

/-- Every deletion test has a witness for an actual edge. The witness
itself is an actual edge, so the argument survives all later rounds. -/
theorem actual_stable (h : Completion A s) (sound : Sound A C) : Stable A C (actual s) := by
  intro z x mem l hx
  obtain ⟨hit,diff⟩ := mem_actual.mp mem
  have xx := mem_components.mpr (show x ∈ line A l ∧ mass s x z ≠ 0 from ⟨hx,hit⟩)
  obtain ⟨y,yy,ne⟩ := h.other_of_different xx diff
  exact ⟨y,(mem_components.mp yy).1,ne,actual_of_other h yy xx ne.symm,
    sound z x y (collinear_of_components xx yy ne) (possible_of_components h xx yy ne)⟩

theorem actual_survives (h : Completion A s) (sound : Sound A C)
    (run : Run A C (initial A) E) : actual s ⊆ E :=
  (actual_stable h sound).survives (actual_initial h) run

theorem actual_core (h : Completion A s) (sound : Sound A C) : actual s ⊆ core A C :=
  (actual_stable h sound).subset_core (actual_initial h)

/-- The graph on a line uses only surviving vertices. -/
def Vertices (A : Table d n) (E : Edges n) (z : Cell n) (l : Line d n) : Finset (Cell n) :=
  (line A l).filter (fun x => Sym2.mk z x ∈ E)

lemma mem_vertices : x ∈ Vertices A E z l ↔ x ∈ line A l ∧ Sym2.mk z x ∈ E := mem_filter

def Clique (C : Test n) (z : Cell n) (U : Finset (Cell n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → C z x y

def TriangleFree (A : Table d n) (C : Test n) (E : Edges n) : Prop :=
  ∀ z l, ∀ x ∈ Vertices A E z l, ∀ y ∈ Vertices A E z l, ∀ w ∈ Vertices A E z l,
    x ≠ y → x ≠ w → y ≠ w → C z x y → C z x w → C z y w → False

def Sparse (A : Table d n) (s : Square n) : Prop :=
  ∀ z l, (components A s z l).card ≤ 2

/-- For any stage retaining all actual edges, each nonsingleton support
is a clique of surviving vertices. -/
theorem support_clique (h : Completion A s) (sound : Sound A C) (retain : actual s ⊆ E)
    (many : 1 < (components A s z l).card) :
    components A s z l ⊆ Vertices A E z l ∧ Clique C z (components A s z l) := by
  constructor
  · intro x hx
    refine mem_vertices.mpr ⟨(mem_components.mp hx).1,retain ?_⟩
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
    by_cases ne : x = a
    · exact actual_of_other h hx hb (ne ▸ ab)
    · exact actual_of_other h hx ha ne
  · intro x hx y hy ne
    exact sound z x y (collinear_of_components hx hy ne) (possible_of_components h hx hy ne)

theorem sparse_of_triangleFree (h : Completion A s) (sound : Sound A C)
    (retain : actual s ⊆ E) (free : TriangleFree A C E) : Sparse A s := by
  intro z l
  by_contra! many
  obtain ⟨sub,cl⟩ := support_clique h sound retain (one_lt_two.trans many)
  obtain ⟨x,hx,y,hy,w,hw,xy,xw,yw⟩ := two_lt_card.mp many
  exact free z l x (sub hx) y (sub hy) w (sub hw) xy xw yw
    (cl x hx y hy xy) (cl x hx w hw xw) (cl y hy w hw yw)

theorem sparse_of_core (h : Completion A s) (sound : Sound A C)
    (free : TriangleFree A C (core A C)) : Sparse A s :=
  sparse_of_triangleFree h sound (actual_core h sound) free

theorem sparse_of_run (h : Completion A s) (sound : Sound A C)
    (run : Run A C (initial A) E) (free : TriangleFree A C E) : Sparse A s :=
  sparse_of_triangleFree h sound (actual_survives h sound run) free

/-- An empty surviving set is even stronger than a triangle-free test. -/
theorem based_of_empty (h : Completion A s) (sound : Sound A C)
    (empty : core A C = ∅) (l : Line d n) : Based s := by
  apply h.based_of_sparse (l := l)
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have edge := actual_core h sound (actual_of_other h hx hy ne)
  rw [empty] at edge
  exact notMem_empty _ edge

/-- The support bound passes from representative completions to
arbitrary relabelings, even when a grid coordinate is moved. -/
theorem Relabel.components_card (e : Relabel A A') (s : Square n) (z : Cell n) (l : Line d n) :
    (components A (s ∘ e.point) z l).card =
      (components A' s (e.point z) (e.rows l)).card := by
  rw [← card_map e.point.toEmbedding]
  congr 1
  ext x
  obtain ⟨w,rfl⟩ := e.point.surjective x
  rw [mem_map_equiv,Equiv.symm_apply_apply,e.components_iff]

theorem Covers.sparse {R : Fin k → Table d n} (coverage : Covers R)
    (test : ∀ i s, Completion (R i) s → Sparse (R i) s)
    (oa : IsOA A) (h : Completion A s) : Sparse A s := by
  obtain ⟨i,⟨e⟩⟩ := coverage A oa
  intro z l
  obtain ⟨w,rfl⟩ := e.point.surjective z
  obtain ⟨m,rfl⟩ := e.rows.surjective l
  rw [← e.components_card]
  exact test i _ (e.pull h) w m

end Nonclassical.Incidence
