import Nonclassical.Reduction
import Nonclassical.Checks

/-!
Independent formulations for the reduction. Matrix weights and ray
multiplicities below use cardinalities of sets. The square hypotheses
come from the expanded Hilbert-space formulation in Nonclassical.Checks.
-/

namespace Nonclassical.Checks
open Finset
open scoped Matrix
variable {n t : ℕ}

private lemma row_count (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    {a | M i a ≠ 0}.ncard = (Transition.row M i).card := by
  have eq : {a | M i a ≠ 0} = (↑(Transition.row M i) : Set (Fin n)) := by
    ext a
    exact Transition.mem_row.symm
  rw [eq, Set.ncard_coe_finset]

private lemma col_count (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n) :
    {i | M i a ≠ 0}.ncard = (Transition.col M a).card := by
  have eq : {i | M i a ≠ 0} = (↑(Transition.col M a) : Set (Fin n)) := by
    ext i
    exact Transition.mem_col.symm
  rw [eq, Set.ncard_coe_finset]

/-- Every column meets at most three rows of weight three. -/
theorem three_check (M : Matrix (Fin n) (Fin n) ℂ) (unitary : M * Mᴴ = 1)
    (weights : ∀ a, 3 ≤ {i | M i a ≠ 0}.ncard) (a : Fin n) :
    {i | M i a ≠ 0 ∧ {b | M i b ≠ 0}.ncard = 3}.ncard ≤ 3 := by
  classical
  have h : M ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff.mpr unitary
  let I := univ.filter (fun i => M i a ≠ 0 ∧ {b | M i b ≠ 0}.ncard = 3)
  have eq : {i | M i a ≠ 0 ∧ {b | M i b ≠ 0}.ncard = 3} = (↑I : Set (Fin n)) := by
    ext i
    simp [I]
  rw [eq, Set.ncard_coe_finset]
  apply Transition.three h _ a I
  · intro i hi
    exact Transition.mem_row.mpr (mem_filter.mp hi).2.1
  · intro i hi
    exact (row_count M i).symm.trans (mem_filter.mp hi).2.2
  · intro b
    rw [← col_count]
    exact weights b

/-- After independent reindexing all nine positions in each diagonal
block are nonzero and all positions outside the blocks are zero. -/
theorem regular_check (M : Matrix (Fin 9) (Fin 9) ℂ) (unitary : Mᴴ * M = 1)
    (rows : ∀ i, {a | M i a ≠ 0}.ncard = 3) (cols : ∀ a, {i | M i a ≠ 0}.ncard = 3) :
    ∃ R C : Fin 3 × Fin 3 ≃ Fin 9, ∀ b d u w : Fin 3,
      M (R (b,u)) (C (d,w)) ≠ 0 ↔ b = d := by
  have h : Transition.Regular M :=
    ⟨Matrix.mem_unitaryGroup_iff'.mpr unitary,
      fun i => (row_count M i).symm.trans (rows i),
      fun a => (col_count M a).symm.trans (cols a)⟩
  obtain ⟨R,C,e⟩ := Transition.regular_blocks (Fintype.card_fin 9) h
  refine ⟨R.symm,C.symm,?_⟩
  intro b d u w
  rw [e, R.apply_symm_apply, C.apply_symm_apply]

variable (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n))

theorem cost_check (hn : 1 < n) (h : Conditions v) {w : ℕ}
    (hw : ∀ (i : Fin t) (y : Fin n × Fin n) (r : Fin n),
      (∀ c, Submodule.span ℂ {v i y} ≠ Submodule.span ℂ {v i (r,c)}) →
      w ≤ {c | inner ℂ (v i (r,c)) (v i y) ≠ 0}.ncard)
    (x : Fin n × Fin n) :
    t + {i | {z | Submodule.span ℂ {v i z} = Submodule.span ℂ {v i x}}.ncard = 1}.ncard *
      (w - 1) ≤ n - 1 := by
  have bound (i) : RowBound (v i) w := by
    intro y r miss
    have e : {c | inner ℂ (v i (r,c)) (v i y) ≠ 0} =
        (↑(support (v i) y r) : Set (Fin n)) := by
      ext c
      rw [Set.mem_ofPred,mem_coe,mem_support]
      exact not_congr inner_eq_zero_symm
    have le := hw i y r miss
    rw [e,Set.ncard_coe_finset] at le
    exact le
  have outer : {i | {z | Submodule.span ℂ {v i z} = Submodule.span ℂ {v i x}}.ncard = 1} =
      (↑(singles v x) : Set (Fin t)) := by
    ext i
    have innerSet : {z | Submodule.span ℂ {v i z} = Submodule.span ℂ {v i x}} =
        (↑(occ (v i) x) : Set (Cell n)) := by
      ext z
      rw [Set.mem_ofPred,mem_coe,mem_occ]
      exact eq_comm
    rw [Set.mem_ofPred,mem_coe,mem_singles,innerSet,Set.ncard_coe_finset,mult]
  rw [outer,Set.ncard_coe_finset]
  exact ((family_iff v).mpr h).singleton_cost hn bound x

/-- Count the indices of outputs with two different sets of row rays.
Every count is over all indices of the original family. -/
theorem p_reduce_check
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : Conditions v) :
    {i : Fin t | ∃ r q : Fin n,
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (q,c)})}.encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (at_most_one param ((family_iff v).mpr h))

/-- The same count using the alternative characterization by two
nonzero projections. -/
theorem projection_check
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : Conditions v) :
    {i : Fin t | ∃ (x : Fin n × Fin n) (r : Fin n), x.1 ≠ r ∧
      ∃ c d : Fin n, c ≠ d ∧ inner ℂ (v i (r,c)) (v i x) ≠ 0 ∧
        inner ℂ (v i (r,d)) (v i x) ≠ 0}.encard ≤ 1 := by
  have hf := (family_iff v).mpr h
  have toNC (i : Fin t) (witness : ∃ (x : Fin n × Fin n) (r : Fin n), x.1 ≠ r ∧
      ∃ c d : Fin n, c ≠ d ∧ inner ℂ (v i (r,c)) (v i x) ≠ 0 ∧
        inner ℂ (v i (r,d)) (v i x) ≠ 0) : IsNonclassical (v i) := by
    obtain ⟨x,r,hr,c,d,ne,hc,hd⟩ := witness
    exact (nonclassical_iff_two (hf.square i)).mpr ⟨x,r,hr,c,d,ne,
      (not_congr inner_eq_zero_symm).mp hc,(not_congr inner_eq_zero_symm).mp hd⟩
  apply Set.encard_le_one_iff_subsingleton.mpr
  intro i hi j hj
  exact p_reduce param hf (toNC i hi) (toNC j hj)

/-- Every output except possibly the designated one is a Latin square
in a single unitary frame with cell phases. The row and column labels
and all of these Latin labels work simultaneously. The designated
output is a basis on each of the other label classes. -/
theorem labels_check
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (h : Conditions v) :
    ∃ (i : Fin t)
      (U : Fin t → EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (L : Fin t ⊕ Bool → Fin n × Fin n → Fin n)
      (a : Fin t → Fin n × Fin n → ℂ),
      L (.inr true) = Prod.fst ∧ L (.inr false) = Prod.snd ∧
      (∀ j, j ≠ i →
        (∀ r, Function.Bijective (fun c => L (.inl j) (r,c))) ∧
        (∀ c, Function.Bijective (fun r => L (.inl j) (r,c))) ∧
        ∀ x, ‖a j x‖ = 1 ∧ U j (v j x) = a j x • EuclideanSpace.single (L (.inl j) x) (1 : ℂ)) ∧
      (∀ j k, j ≠ .inl i → k ≠ .inl i → j ≠ k →
        Function.Bijective (fun x => (L j x,L k x))) ∧
      ∀ j, j ≠ .inl i → ∀ b : Fin n,
        Full (fun z : {z : Fin n × Fin n // L j z = b} => v i z.val) := by
  have hf := (family_iff v).mpr h
  obtain ⟨i,B,L,a,_,e⟩ := p_reduce_labels param hf
  refine ⟨i,fun j => (B j).repr,gridLabels L,a,rfl,rfl,?_,?_,?_⟩
  · intro j ne
    have r := e.realize j ne
    refine ⟨r.latin.row,r.latin.col,fun x => ⟨r.phase x,?_⟩⟩
    rw [r.entry x, LinearIsometryEquiv.map_smul, (B j).repr_self]
    rfl
  · exact fun j k hj hk => e.pair j (mem_competitors.mpr hj) k (mem_competitors.mpr hk)
  · exact fun _ hj b => (basis_iff _).mp (e.line_basis hf (mem_competitors.mpr hj) b)

/-- The order-nine obstruction for a single square uses only its line
bases. At least one comparison has a support of size other than three. -/
theorem grid_check (s : Fin 9 × Fin 9 → EuclideanSpace ℂ (Fin 9))
    (rows : ∀ r, Full (fun c => s (r,c))) (cols : ∀ c, Full (fun r => s (r,c))) :
    ∃ (x : Fin 9 × Fin 9) (r : Fin 9), r ≠ x.1 ∧
      {c | inner ℂ (s (r,c)) (s x) ≠ 0}.ncard ≠ 3 := by
  have hs : IsSquare s :=
    ⟨fun r => (basis_iff _).mpr (rows r),fun c => (basis_iff _).mpr (cols c)⟩
  by_contra! h
  apply Nine.no_all_three hs
  intro x r hr
  have e : {c | inner ℂ (s (r,c)) (s x) ≠ 0} =
      (↑(support s x r) : Set (Fin 9)) := by
    ext c
    rw [Set.mem_ofPred,mem_coe,mem_support]
    exact not_congr inner_eq_zero_symm
  have count := h x r hr
  rw [e,Set.ncard_coe_finset] at count
  exact count

end Nonclassical.Checks

#print axioms Nonclassical.IsSquare.transition_unitary
#print axioms Nonclassical.Transition.no_single
#print axioms Nonclassical.Transition.four_letters
#print axioms Nonclassical.Transition.closed_rectangle
#print axioms Nonclassical.Transition.three
#print axioms Nonclassical.Transition.Regular.component_size
#print axioms Nonclassical.Transition.Regular.component_three
#print axioms Nonclassical.Transition.Regular.same
#print axioms Nonclassical.Transition.regular_blocks
#print axioms Nonclassical.Nine.one_block
#print axioms Nonclassical.Nine.no_all_three
#print axioms Nonclassical.IsFamily.singleton_cost
#print axioms Nonclassical.IsFamily.tight_packing
#print axioms Nonclassical.reduce_seven
#print axioms Nonclassical.reduce_eight
#print axioms Nonclassical.IsFamily.full_intersection
#print axioms Nonclassical.Nine.simultaneous
#print axioms Nonclassical.Nine.positions_hit
#print axioms Nonclassical.Nine.positions_many
#print axioms Nonclassical.IsFamily.count_both
#print axioms Nonclassical.IsFamily.joint_count
#print axioms Nonclassical.IsFamily.matching_bound
#print axioms Nonclassical.Nine.joint_lower_36
#print axioms Nonclassical.Nine.joint_upper_32
#print axioms Nonclassical.Nine.one_without_full
#print axioms Nonclassical.Nine.no_full
#print axioms Nonclassical.reduce_nine
#print axioms Nonclassical.p_reduce
#print axioms Nonclassical.at_most_one
#print axioms Nonclassical.others_classical
#print axioms Nonclassical.p_reduce_set
#print axioms Nonclassical.IsFamily.labels_outside
#print axioms Nonclassical.LabelsOutside.line_basis
#print axioms Nonclassical.p_reduce_labels
#print axioms Nonclassical.Checks.three_check
#print axioms Nonclassical.Checks.regular_check
#print axioms Nonclassical.Checks.grid_check
#print axioms Nonclassical.Checks.cost_check
#print axioms Nonclassical.Checks.p_reduce_check
#print axioms Nonclassical.Checks.projection_check
#print axioms Nonclassical.Checks.labels_check
