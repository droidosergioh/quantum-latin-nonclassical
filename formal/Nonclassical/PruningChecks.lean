import Nonclassical.SparseCertificates
import Nonclassical.IncidenceChecks

/-!
Independent checks for sec:sw. The positional test below uses ordinary
functions on the entire point set and the sums over all lines. The graph
vertices are unordered pairs, with both orientations subject to deletion.
-/

namespace Nonclassical.Checks
open Finset Incidence
variable {d n : ℕ}

theorem column_check {I J K : Type} [Fintype I] [Fintype J] [Field K]
    (M : Matrix I J K) (j : J) :
    (∃ v : J → K, (∀ i, ∑ k, M i k * v k = 0) ∧ v j ≠ 0) ↔
      (M.submatrix id (fun a : {k // k ≠ j} => a.val)).rank = M.rank := by
  classical
  rw [← show Live M j ↔ (M.submatrix id (fun a : {k // k ≠ j} => a.val)).rank = M.rank
    from live_iff_rank M j]
  exact exists_congr fun _ =>
    and_congr_left fun _ => ⟨fun h => funext h,fun h => congrFun h⟩

def ActiveColumn (K : Type) [AddCommMonoid K] (A : Fin d → Fin n × Fin n → Fin n)
    (z x y : Fin n × Fin n) : Prop :=
  ∃ f : Fin n × Fin n → K, (∀ u, f u ≠ 0 → Allowed A x y u) ∧ ZeroLines A f ∧ f z ≠ 0

theorem position_check (K : Type) [Ring K] (A : Table d n) (z x y : Cell n) :
    Possible K A z x y ↔ ActiveColumn K A z x y := by
  constructor
  · rintro ⟨hz,v,ker,live⟩
    let f (u : Cell n) : K := if hu : u ∈ B A x y then v ⟨u,hu⟩ else 0
    have off (u) (hu : u ∉ B A x y) : f u = 0 := by simp [f,hu]
    have extn : (fun w : ↥(B A x y) => f w.val) = v := by
      funext w
      simp [f,w.property]
    refine ⟨f,fun u hu => allowed_check.mp (by
      by_contra miss
      exact hu (off u miss)),?_,by simpa only [f,dite_eq_left hz] using live⟩
    intro j b
    change ∑ u ∈ line A (j,b), f u = 0
    rw [← mulVec_line _ off,extn,ker]
    rfl
  · rintro ⟨f,supp,lines,live⟩
    have off (u) (hu : u ∉ B A x y) : f u = 0 := by
      by_contra ne
      exact hu (allowed_check.mpr (supp u ne))
    exact ⟨allowed_check.mpr (supp z live),fun w => f w.val,
      funext fun l => (mulVec_line f off l).trans (lines l.1 l.2),live⟩

theorem modular_position_check (A : Fin 4 → Fin 8 × Fin 8 → Fin 8)
    (oa : ∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z)))
    (z x y : Fin 8 × Fin 8) (ne : x ≠ y) (same : ∃ j, A j x = A j y) :
    (ActiveColumn ℚ A z x y ↔ ActiveColumn ℂ A z x y) ∧
    (ActiveColumn ℂ A z x y ↔ ActiveColumn (ZMod 10000019) A z x y) := by
  rw [← position_check,← position_check,← position_check]
  have e := Eight.position oa (show Collinear A x y from ⟨ne,same⟩) z
  have : Fact (Nat.Prime 10000019) := ⟨Eight.prime⟩
  rw [preservesRank_eq] at e
  exact ⟨possible_rat_iff _ _ _ _,e⟩

theorem erase_check (A : Table d n) (C : Test n) (E F : Edges n) :
    Erase A C E F ↔
      ∃ z x, Sym2.mk z x ∈ E ∧
      (∃ j, ∀ y, A j y = A j x → x ≠ y → Sym2.mk z y ∈ E → ¬ C z x y) ∧
      F = E.erase (Sym2.mk z x) := by
  unfold Erase Eligible
  apply exists_congr
  intro z
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  push Not
  constructor
  · rintro ⟨l,hx,bad⟩
    exact ⟨l.1,fun y eq => bad y (mem_line.mpr (eq.trans (mem_line.mp hx)))⟩
  · rintro ⟨j,bad⟩
    exact ⟨(j,A j x),mem_line.mpr rfl,fun y hy => bad y (mem_line.mp hy)⟩

theorem survival_check (A : Table d n) (s : Square n) (h : LinesFull A s)
    (C : Test n) (overestimate : ∀ z x y, x ≠ y → (∃ j, A j x = A j y) →
      ActiveColumn ℂ A z x y → C z x y)
    (E : Edges n) (run : Run A C (initial A) E)
    (z x : Fin n × Fin n) (hit : inner ℂ (s x) (s z) ≠ 0)
    (diff : Submodule.span ℂ {s x} ≠ Submodule.span ℂ {s z}) :
    Sym2.mk z x ∈ E := by
  have sound : Sound A C := fun z x y c live =>
    overestimate z x y c.1 c.2 ((position_check _ _ _ _ _).mp live)
  exact actual_survives ((completion_check A s).mpr h) sound run
    (mem_actual.mpr ⟨mass_ne.mpr hit,diff⟩)

theorem stability_check (A : Table d n) (C : Test n) (E : Edges n)
    (run : Run A C (initial A) E) (terminal : ∀ F, ¬ Erase A C E F) :
    E = (round A C)^[(initial A).card] (initial A) := by
  apply terminal_eq_core run
  intro z x mem
  by_contra fail
  exact terminal _ ⟨z,x,mem,fail,rfl⟩

lemma component_card_check (A : Table d n) (s : Square n) (z : Cell n) (j : Fin d) (b : Fin n) :
    {x | A j x = b ∧ inner ℂ (s x) (s z) ≠ 0}.ncard = (components A s z (j,b)).card := by
  have eq : {x | A j x = b ∧ inner ℂ (s x) (s z) ≠ 0} =
      (↑(components A s z (j,b)) : Set (Cell n)) := by
    ext x
    rw [Set.mem_ofPred,mem_coe,mem_components,mem_line,mass_ne]
  rw [eq,Set.ncard_coe_finset]

/-- Every deletion stage is admissible if its surviving graphs are
already triangle-free. -/
theorem pruning_check (A : Table d n) (s : Square n) (h : LinesFull A s)
    (E : Edges n) (run : Run A (ActiveColumn ℂ A) (initial A) E)
    (free : ∀ z (j : Fin d) (b : Fin n) x y w, A j x = b → A j y = b → A j w = b →
      Sym2.mk z x ∈ E → Sym2.mk z y ∈ E → Sym2.mk z w ∈ E →
      x ≠ y → x ≠ w → y ≠ w → ActiveColumn ℂ A z x y → ActiveColumn ℂ A z x w →
        ActiveColumn ℂ A z y w → False) :
    ∀ z j b, {x | A j x = b ∧ inner ℂ (s x) (s z) ≠ 0}.ncard ≤ 2 := by
  have sound : Sound A (ActiveColumn ℂ A) :=
    fun z x y _ => (position_check ℂ A z x y).mp
  have triangles : TriangleFree A (ActiveColumn ℂ A) E := by
    intro z l x hx y hy w hw
    obtain ⟨lx,ex⟩ := mem_vertices.mp hx
    obtain ⟨ly,ey⟩ := mem_vertices.mp hy
    obtain ⟨lw,ew⟩ := mem_vertices.mp hw
    exact free z l.1 l.2 x y w (mem_line.mp lx) (mem_line.mp ly) (mem_line.mp lw) ex ey ew
  intro z j b
  rw [component_card_check]
  exact sparse_of_run ((completion_check A s).mpr h) sound run triangles z (j,b)

theorem shortcut_check (A : Table d n) (s : Square n) (h : LinesFull A s)
    (j : Fin d) (b : Fin n)
    (disjoint : ∀ x y w, A j x = b → A j y = b → A j w = b → x ≠ y → x ≠ w →
      ¬ TrivialKernel (ZMod 2) A x y → ¬ TrivialKernel (ZMod 5) A x y →
      ¬ TrivialKernel (ZMod 2) A x w → ¬ TrivialKernel (ZMod 5) A x w → y = w) :
    ∀ z k a, {x | A k x = a ∧ inner ℂ (s x) (s z) ≠ 0}.ncard ≤ 2 := by
  have test : Shortcut A (j,b) := by
    intro x hx y hy w hw xy xw ry rw'
    apply disjoint x y w (mem_line.mp hx) (mem_line.mp hy) (mem_line.mp hw) xy xw
    · exact fun f => ry (.inl ((kernel_check _ _ _ _).mpr f))
    · exact fun f => ry (.inr (.inl ((kernel_check _ _ _ _).mpr f)))
    · exact fun f => rw' (.inl ((kernel_check _ _ _ _).mpr f))
    · exact fun f => rw' (.inr (.inl ((kernel_check _ _ _ _).mpr f)))
  intro z k a
  rw [component_card_check]
  exact test.sparse ((completion_check A s).mpr h) z (k,a)

theorem block_check (A : Table d n) (s : Square n) (h : LinesFull A s)
    (small : ∀ z j b, {x | A j x = b ∧ inner ℂ (s x) (s z) ≠ 0}.ncard ≤ 2)
    (j : Fin d) (b : Fin n) (x : Cell n) (hx : A j x = b) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin n)), s x ∈ U ∧
      (Module.finrank ℂ U = 1 ∨ Module.finrank ℂ U = 2) ∧
      ∀ k a, {z | A k z = a ∧ s z ∈ U}.ncard = Module.finrank ℂ U := by
  have hc := (completion_check A s).mpr h
  have sp : Sparse A s := by
    intro z l
    rw [← show {x | A l.1 x = l.2 ∧ inner ℂ (s x) (s z) ≠ 0}.ncard =
      (components A s z l).card from component_card_check _ _ _ _ _]
    exact small _ _ _
  have m := sp.matching hc (j,b)
  let U := block A s (j,b) x
  have dim : Module.finrank ℂ (face s U) = U.card := hc.face_dimension block_sub
  refine ⟨face s U,generator_mem _ (self_block (mem_line.mpr hx)),?_,?_⟩
  · rw [dim]
    exact m.size (mem_line.mpr hx)
  · intro k a
    have eq : {z | A k z = a ∧ s z ∈ face s U} =
        (↑(line A (k,a) ∩ inside s U) : Set (Cell n)) := by
      ext z
      rw [Set.mem_ofPred,mem_coe,mem_inter,mem_line,mem_inside]
    rw [eq,Set.ncard_coe_finset,dim]
    exact m.slice_card hc x (k,a)

theorem sparse_eight_check (v : Fin 3 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8))
    (h : Conditions v) (i : Fin 3)
    (others : ∀ j, j ≠ i → ∀ r q,
      Set.range (fun c => Submodule.span ℂ {v j (r,c)}) =
      Set.range (fun c => Submodule.span ℂ {v j (q,c)}))
    {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i)) (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species 4 8) ≤ k) (test : ∀ i, Eight.Certified (R i)) :
    ∀ z r, {x : Fin 8 × Fin 8 | x.1 = r ∧ inner ℂ (v i x) (v i z) ≠ 0}.ncard ≤ 2 := by
  have hf := (family_iff v).mpr h
  obtain ⟨_,_,_,_,result⟩ := sparse_eight hf
    (fun j ne => (classical_iff_rows (hf.square j)).mpr (others j ne))
    R legal different bound test
  exact fun z r => result (.inr true) (mem_competitors.mpr (by simp)) r z

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.Erase.strict
#print axioms Nonclassical.Incidence.Stable.preserved
#print axioms Nonclassical.Incidence.Stable.survives
#print axioms Nonclassical.Incidence.exists_stable
#print axioms Nonclassical.Incidence.stable_unique
#print axioms Nonclassical.Incidence.rounds_stable
#print axioms Nonclassical.Incidence.core_stable
#print axioms Nonclassical.Incidence.Stable.subset_core
#print axioms Nonclassical.Incidence.terminal_eq_core
#print axioms Nonclassical.Incidence.run_core
#print axioms Nonclassical.Incidence.core_mono
#print axioms Nonclassical.Incidence.possible_of_components
#print axioms Nonclassical.Incidence.actual_initial
#print axioms Nonclassical.Incidence.actual_stable
#print axioms Nonclassical.Incidence.actual_survives
#print axioms Nonclassical.Incidence.actual_core
#print axioms Nonclassical.Incidence.support_clique
#print axioms Nonclassical.Incidence.sparse_of_triangleFree
#print axioms Nonclassical.Incidence.sparse_of_core
#print axioms Nonclassical.Incidence.sparse_of_run
#print axioms Nonclassical.Incidence.based_of_empty
#print axioms Nonclassical.Incidence.Covers.sparse
#print axioms Nonclassical.Incidence.live_iff_span
#print axioms Nonclassical.Incidence.live_iff_rank
#print axioms Nonclassical.Incidence.possible_iff_rank
#print axioms Nonclassical.Incidence.SmallMinors.live_iff
#print axioms Nonclassical.Incidence.possible_rat_iff
#print axioms Nonclassical.Incidence.possible_mod_iff
#print axioms Nonclassical.Incidence.det_sq_bound
#print axioms Nonclassical.Incidence.integer_det_sq_bound
#print axioms Nonclassical.Incidence.column_sq
#print axioms Nonclassical.Incidence.incidence_minor_sq
#print axioms Nonclassical.Incidence.small_incidence_minors
#print axioms Nonclassical.Incidence.sound_mod
#print axioms Nonclassical.Incidence.core_mod
#print axioms Nonclassical.Incidence.Eight.prime
#print axioms Nonclassical.Incidence.Eight.minor_bound
#print axioms Nonclassical.Incidence.Eight.small_minors
#print axioms Nonclassical.Incidence.Eight.exact_ranks
#print axioms Nonclassical.Incidence.Eight.position
#print axioms Nonclassical.Incidence.Eight.same_core
#print axioms Nonclassical.Incidence.Eight.sparse
#print axioms Nonclassical.Incidence.two_block
#print axioms Nonclassical.Incidence.Sparse.matching
#print axioms Nonclassical.Incidence.Completion.face_dimension
#print axioms Nonclassical.Incidence.Completion.face_iff
#print axioms Nonclassical.Incidence.Completion.disjoint_faces
#print axioms Nonclassical.Incidence.Matching.size
#print axioms Nonclassical.Incidence.Matching.equal_or_disjoint
#print axioms Nonclassical.Incidence.Matching.slice_span
#print axioms Nonclassical.Incidence.Matching.slice_card
#print axioms Nonclassical.Incidence.matching_iff_sparse
#print axioms Nonclassical.Incidence.Shortcut.matching
#print axioms Nonclassical.Incidence.Shortcut.sparse
#print axioms Nonclassical.Incidence.Eight.catalogue_sparse
#print axioms Nonclassical.LabelsOutside.line_sparse
#print axioms Nonclassical.sparse_eight
#print axioms Nonclassical.Checks.column_check
#print axioms Nonclassical.Checks.position_check
#print axioms Nonclassical.Checks.modular_position_check
#print axioms Nonclassical.Checks.erase_check
#print axioms Nonclassical.Checks.survival_check
#print axioms Nonclassical.Checks.stability_check
#print axioms Nonclassical.Checks.component_card_check
#print axioms Nonclassical.Checks.pruning_check
#print axioms Nonclassical.Checks.shortcut_check
#print axioms Nonclassical.Checks.block_check
#print axioms Nonclassical.Checks.sparse_eight_check
