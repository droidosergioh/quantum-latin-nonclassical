import Nonclassical.FixedCompanions
import Nonclassical.EightWitness
import Nonclassical.PruningChecks

/-!
Independent checks for the structural implications after support pruning.
Here cuts are tested on actual pairs of classes and the count uses sets
of complex spans. No input lists or species totals are supplied.
-/

namespace Nonclassical.Checks
open Finset Incidence
variable {d n : ℕ}

def TransversalTest (A : Fin d → Fin n × Fin n → Fin n)
    (L : Fin n × Fin n → Fin n) : Prop :=
  ∀ j b, ∀ i, ∃! z, A j z = b ∧ L z = i

lemma transversal_check (A : Table d n) (L : Symbols n) :
    Transversals A L ↔ TransversalTest A L := by
  constructor
  · intro latin j b i
    obtain ⟨z,hz⟩ := (latin (j,b)).surjective i
    refine ⟨z.val,⟨z.property,hz⟩,?_⟩
    rintro w ⟨hw,eq⟩
    exact congrArg Subtype.val ((latin (j,b)).injective
      (a₁ := ⟨w,hw⟩) (a₂ := z) (eq.trans hz.symm))
  · intro test l
    constructor
    · intro z w eq
      exact Subtype.ext ((test l.1 l.2 (L w.val)).unique ⟨z.property,eq⟩ ⟨w.property,rfl⟩)
    · intro i
      obtain ⟨z,⟨hz,eq⟩,_⟩ := test l.1 l.2 i
      exact ⟨⟨z,hz⟩,eq⟩

/-- A nonempty proper subset of the union with no crossing collinearity. -/
def Disconnected (A : Fin d → Fin n × Fin n → Fin n)
    (L : Fin n × Fin n → Fin n) (i j : Fin n) : Prop :=
  ∃ S : Set (Fin n × Fin n), S.Nonempty ∧ S ⊂ {z | L z = i ∨ L z = j} ∧
    ∀ x ∈ S, ∀ y, (L y = i ∨ L y = j) → y ∉ S → ∀ k, A k x ≠ A k y

lemma cut_check (A : Table d n) (L : Symbols n) (i j : Fin n) :
    Separated A L i j ↔ Disconnected A L i j := by
  classical
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨z,hz,zs⟩ := h.left
    obtain ⟨w,hw,ws⟩ := h.right
    refine ⟨{x | InPair L i j x ∧ x ∈ U},⟨z,hz,zs⟩,
      ⟨fun _ hx => hx.1,fun rev => ws (rev hw).2⟩,?_⟩
    rintro x ⟨hx,xs⟩ y hy out k eq
    have ne : x ≠ y := by rintro rfl; exact out ⟨hx,xs⟩
    exact out ⟨hy,(h.closed x y ⟨ne,k,eq⟩ hx hy).mp xs⟩
  · rintro ⟨S,⟨z,hz⟩,⟨sub,strict⟩,away⟩
    obtain ⟨w,hw,ws⟩ := Set.not_subset.mp strict
    have stay (x y) (c : Collinear A x y) (hy : InPair L i j y) (hx : x ∈ S) : y ∈ S := by
      by_contra out
      obtain ⟨k,eq⟩ := c.2
      exact away x hx y hy out k eq
    refine ⟨S.toFinset,⟨z,sub hz,by simpa using hz⟩,⟨w,hw,by simpa using ws⟩,?_⟩
    intro x y c hx hy
    simp only [Set.mem_toFinset]
    have rev : Collinear A y x := ⟨c.1.symm,by obtain ⟨k,e⟩ := c.2; exact ⟨k,e.symm⟩⟩
    exact ⟨stay _ _ c hy,stay _ _ rev hx⟩

def MatchingTest (A : Fin d → Fin n × Fin n → Fin n) (j : ℕ) : Prop :=
  ∃ (L : Fin n × Fin n → Fin n) (m : Fin n → Fin n),
    TransversalTest A L ∧ (∀ i, m (m i) = i) ∧
    (∀ i, m i ≠ i → Disconnected A L i (m i)) ∧
    2*j ≤ {i | m i ≠ i}.ncard

theorem matching_check (A : Table d n) (j : ℕ) : HasMatching A j ↔ MatchingTest A j := by
  have count (m : Fin n → Fin n) (inv : Function.Involutive m) :
      {i | m i ≠ i}.ncard = 2 * (starts m).card := by
    have eq : {i | m i ≠ i} = (↑(moved m) : Set (Fin n)) := by ext; exact mem_moved.symm
    rw [eq,Set.ncard_coe_finset,moved_card inv]
  constructor
  · rintro ⟨L,m,pair,le⟩
    exact ⟨L,m,(transversal_check _ _).mp pair.latin,pair.paired,
      fun i ne => (cut_check _ _ _ _).mp (pair.eligible i ne),
      by rw [count m pair.paired]; omega⟩
  · rintro ⟨L,m,h,inv,works,le⟩
    rw [count m inv] at le
    exact ⟨L,m,⟨(transversal_check _ _).mpr h,inv,
      fun i ne => (cut_check _ _ _ _).mpr (works i ne)⟩,by omega⟩

theorem realize_check (A : Table 4 8) (j : ℕ) (matching : MatchingTest A j) :
    ∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), LinesFull A s ∧
      (Set.range (fun z => Submodule.span ℂ {s z})).ncard = 8 + 2*j := by
  obtain ⟨s,h,eq⟩ := ((matching_check A j).mpr matching).realize (0,0)
  exact ⟨s,(completion_check _ _).mp h,eq⟩

theorem spectrum_check (A : Fin 4 → Fin 8 × Fin 8 → Fin 8)
    (oa : ∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z)))
    (test : Eight.Certified A) (q : ℕ) :
    (∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), LinesFull A s ∧
      (Set.range (fun z => Submodule.span ℂ {s z})).ncard = q) ↔
      ∃ j, q = 8 + 2*j ∧ MatchingTest A j := by
  simp only [← completion_check,← matching_check]
  exact Eight.spectrum oa test q

theorem count_check {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i)) (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species 4 8) ≤ k) (test : ∀ i, Eight.Certified (R i)) :
    Nat.card {q : Species 4 8 // Admitting q} =
      Nat.card {i : Fin k // MatchingTest (R i) 1} := by
  simp only [← matching_check]
  exact Eight.Evidence.count ⟨legal,different,bound,test⟩

theorem bases_check (A : Table 4 8) (s : Square 8) (h : LinesFull A s)
    (oa : IsOA A)
    (small : ∀ z j a, {x | A j x = a ∧ inner ℂ (s x) (s z) ≠ 0}.ncard ≤ 2) :
    ∃ (L : Fin 8 × Fin 8 → Fin 8) (m : Fin 8 → Fin 8) (b : Fin 8 × Fin 8 → Bool)
      (B C : Fin 8 → EuclideanSpace ℂ (Fin 8)) (a : Fin 8 × Fin 8 → ℂ),
      TransversalTest A L ∧ (∀ i, m (m i) = i) ∧ Full B ∧ Full C ∧
      (∀ i, m i = i → C i = B i) ∧
      (∀ i j, inner ℂ (B i) (C j) ≠ 0 ↔ i = j ∨ i = m j) ∧
      (∀ z w, z ≠ w → (∃ j, A j z = A j w) → m (L z) = L w → b z = b w) ∧
      (∀ z, ‖a z‖ = 1) ∧ ∀ z, s z = a z • (if b z then C (L z) else B (L z)) := by
  have sp : Sparse A s := by
    intro z l
    exact (component_card_check A s z l.1 l.2).symm.le.trans (small z l.1 l.2)
  obtain ⟨L,m,b,plan,⟨B,C,a,fixed,support,unit,he⟩,_,_⟩ :=
    changes_of_basis oa (by decide) ((completion_check A s).mpr h) sp (0,0)
  exact ⟨L,m,b,B,C,a,(transversal_check _ _).mp plan.latin,plan.paired,
    (basis_iff _).mp ⟨B,rfl⟩,(basis_iff _).mp ⟨C,rfl⟩,fixed,support,
    fun z w ne same => plan.cut z w ⟨ne,same⟩,unit,he⟩

theorem fixed_spectrum_check (v : Fin 3 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8))
    (i : Fin 3) (B : Fin 3 → Basis 8) (L : Fin 3 → Symbols 8) (a : Fin 3 → Cell 8 → ℂ)
    (oa : IsOA (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (B j) (L j) (a j))
    (test : Eight.Certified (outsideTable i L)) (q : ℕ) :
    (∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), Conditions (Function.update v i s) ∧
      (Set.range (fun z => Submodule.span ℂ {s z})).ncard = q) ↔
      ∃ j, q = 8 + 2*j ∧ MatchingTest (outsideTable i L) j := by
  simp only [← family_iff,← matching_check]
  exact fixed_spectrum oa others test q

theorem family_spectrum_check {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i)) (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species 4 8) ≤ k) (test : ∀ i, Eight.Certified (R i))
    (i : Fin 3) (q : ℕ) :
    (∃ v : Fin 3 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), Conditions v ∧
      (∀ j, j ≠ i → ∀ r p,
        Set.range (fun c => Submodule.span ℂ {v j (r,c)}) =
        Set.range (fun c => Submodule.span ℂ {v j (p,c)})) ∧
      (Set.range (fun z => Submodule.span ℂ {v i z})).ncard = q) ↔
      ∃ (r : Fin k) (j : ℕ), q = 8 + 2*j ∧ MatchingTest (R r) j := by
  have data : Eight.Evidence R := ⟨legal,different,bound,test⟩
  simp only [← family_iff,← matching_check]
  rw [← data.spectrum]
  apply exists_congr
  intro v
  apply and_congr_right
  intro h
  apply and_congr_left
  intro _
  exact forall_congr' fun j =>
    forall_congr' fun _ => (classical_iff_rows (h.square j)).symm

theorem attainable_check (i : Fin 3) (j : ℕ) (pos : 0 < j) (le : j ≤ 4) :
    ∃ v : Fin 3 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), Conditions v ∧
      (∀ k, k ≠ i → ∀ r p,
        Set.range (fun c => Submodule.span ℂ {v k (r,c)}) =
        Set.range (fun c => Submodule.span ℂ {v k (p,c)})) ∧
      (∃ r p, Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
        Set.range (fun c => Submodule.span ℂ {v i (p,c)})) ∧
      (Set.range (fun z => Submodule.span ℂ {v i z})).ncard = 8 + 2*j := by
  obtain ⟨v,h,others,nc,count⟩ := Eight.attainable i j pos le
  exact ⟨v,(family_iff v).mp h,fun k ne =>
    (classical_iff_rows (h.square k)).mp (others k ne),nc,count⟩

theorem witness_check :
    ∃ A : Fin 4 → Fin 8 × Fin 8 → Fin 8,
      (∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z))) ∧
      MatchingTest A 4 ∧
      ∀ j : ℕ, j ≤ 4 → ∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8),
        LinesFull A s ∧ (Set.range (fun z => Submodule.span ℂ {s z})).ncard = 8 + 2*j := by
  refine ⟨Eight.Example.array,Eight.Example.oa,(matching_check _ _).mp Eight.Example.four,?_⟩
  intro j le
  obtain ⟨s,h,eq⟩ := Eight.Example.completion j le
  exact ⟨s,(completion_check _ _).mp h,eq⟩

/-- Transport the spectrum from one certified representative, with no
    certificate assumed for the relabeled array. -/
theorem representative_check (R A : Table 4 8)
    (oa : IsOA R) (test : Eight.Certified R) (e : Relabel R A) (q : ℕ) :
    (∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), LinesFull A s ∧
      (Set.range (fun z => Submodule.span ℂ {s z})).ncard = q) ↔
      ∃ j, q = 8 + 2*j ∧ MatchingTest R j := by
  simp only [← completion_check, ← matching_check]
  rw [← Eight.spectrum oa test q]
  constructor
  · rintro ⟨s,h,eq⟩
    exact ⟨_, e.pull h, (rayCount_permute s e.point).trans eq⟩
  · rintro ⟨s,h,eq⟩
    exact ⟨_, e.symm.pull h, (rayCount_permute s e.symm.point).trans eq⟩

/-- Each representative with a four-edge matching supplies the entire
    spectrum for any prescribed companions belonging to its species. -/
theorem species_spectrum_check (R : Table 4 8)
    (oa : IsOA R) (test : Eight.Certified R) (four : MatchingTest R 4)
    (v : Fin 3 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8))
    (i : Fin 3) (B : Fin 3 → Basis 8) (L : Fin 3 → Symbols 8) (a : Fin 3 → Cell 8 → ℂ)
    (e : Relabel R (outsideTable i L))
    (others : ∀ j, j ≠ i → Realizes (v j) (B j) (L j) (a j)) (q : ℕ) :
    (∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), Conditions (Function.update v i s) ∧
      (Set.range (fun z => Submodule.span ℂ {s z})).ncard = q) ↔
      (q = 8 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 16) := by
  simp only [← family_iff, update_iff_completion (e.symm.oa oa) others, completion_check]
  rw [representative_check R _ oa test e q]
  simp only [← matching_check] at four ⊢
  constructor
  · rintro ⟨j,eq,l,m,pair,le⟩
    have cap := starts_bound pair.paired
    omega
  · intro choice
    obtain ⟨l,m,pair,le⟩ := four
    exact ⟨(q-8)/2,by omega,l,m,pair,by omega⟩

/-- A support calculation on R suffices for the decomposition on A.
    No census, test on A or choice of grid coordinates is needed. -/
theorem representative_bases_check (R A : Table 4 8)
    (oa : IsOA R) (test : Eight.Certified R) (e : Relabel R A)
    (s : Square 8) (h : LinesFull A s) :
    ∃ (L : Fin 8 × Fin 8 → Fin 8) (m : Fin 8 → Fin 8) (b : Fin 8 × Fin 8 → Bool)
      (B C : Fin 8 → EuclideanSpace ℂ (Fin 8)) (a : Fin 8 × Fin 8 → ℂ),
      TransversalTest A L ∧ (∀ i, m (m i) = i) ∧ Full B ∧ Full C ∧
      (∀ i, m i = i → C i = B i) ∧
      (∀ i j, inner ℂ (B i) (C j) ≠ 0 ↔ i = j ∨ i = m j) ∧
      (∀ z w, z ≠ w → (∃ j, A j z = A j w) → m (L z) = L w → b z = b w) ∧
      (∀ z, ‖a z‖ = 1) ∧ ∀ z, s z = a z • (if b z then C (L z) else B (L z)) := by
  have sp : Sparse R (s ∘ e.point) :=
    test.sparse oa (e.pull ((completion_check A s).mpr h))
  have spA : Sparse A s := by
    intro z l
    obtain ⟨w,rfl⟩ := e.point.surjective z
    obtain ⟨m,rfl⟩ := e.rows.surjective l
    rw [← e.components_card]
    exact sp w m
  apply bases_check A s h (e.symm.oa oa)
  intro z j c
  rw [component_card_check A s z j c]
  exact spA z (j,c)

/-- An admitting species, stated using the number of spans of an actual
    completion rather than an internal predicate for classicality. -/
def MoreThanEight (q : Species 4 8) : Prop :=
  ∃ (I : Input 4 8), species I = q ∧
    ∃ s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8), LinesFull I.val s ∧
      8 < (Set.range (fun z => Submodule.span ℂ {s z})).ncard

theorem more_than_eight_check (q : Species 4 8) : MoreThanEight q ↔ Admitting q := by
  constructor
  · rintro ⟨I,eq,s,h,more⟩
    have comp := (completion_check I.val s).mpr h
    exact ⟨I,eq,s,comp,(comp.nonclassical_iff (0,0)).mpr more⟩
  · rintro ⟨I,eq,s,comp,nb⟩
    exact ⟨I,eq,s,(completion_check I.val s).mp comp,(comp.nonclassical_iff (0,0)).mp nb⟩

/-- Distinct positive records always give distinct admitting species.
    Only surjectivity requires a coverage bound. -/
theorem record_map_check {k : ℕ} (R : Fin k → Table 4 8)
    (legal : ∀ i, IsOA (R i)) (different : Function.Injective (fun i => signature (R i)))
    (test : ∀ i, Eight.Certified (R i)) :
    ∃ f : {i : Fin k // MatchingTest (R i) 1} → {q : Species 4 8 // MoreThanEight q},
      (∀ i, (f i).val = species ⟨R i.val,legal i.val⟩) ∧ Function.Injective f ∧
      (Nat.card (Species 4 8) ≤ k → Function.Surjective f) := by
  let I (i) : Input 4 8 := ⟨R i,legal i⟩
  have link (i : Fin k) : Admits (R i) ↔ MatchingTest (R i) 1 :=
    (Eight.admits_iff (legal i) (test i)).trans
      (matching_one_iff.symm.trans (matching_check _ _))
  let f (i : {i : Fin k // MatchingTest (R i) 1}) : {q : Species 4 8 // MoreThanEight q} :=
    ⟨species (I i.val),(more_than_eight_check _).mpr
      ((admitting_iff (I i.val)).mpr ((link i.val).mpr i.property))⟩
  refine ⟨f,fun _ => rfl,?_,?_⟩
  · intro a b eq
    have he : species (I a.val) = species (I b.val) := congrArg Subtype.val eq
    obtain ⟨e⟩ := (species_eq _ _).mp he
    exact Subtype.ext (different e.signature_eq)
  · intro bound q
    obtain ⟨J,hq,realizable⟩ := (more_than_eight_check _).mp q.property
    obtain ⟨i,⟨e⟩⟩ := covers_of_records R legal different bound J.val J.property
    have hit := (link i).mp (e.admits realizable)
    exact ⟨⟨i,hit⟩,Subtype.ext (((species_eq (I i) J).mpr ⟨e⟩).trans hq)⟩

end Nonclassical.Checks

#print axioms Nonclassical.Checks.representative_bases_check
#print axioms Nonclassical.Checks.more_than_eight_check
#print axioms Nonclassical.Checks.record_map_check

#print axioms Nonclassical.Checks.representative_check
#print axioms Nonclassical.Checks.species_spectrum_check

#print axioms Nonclassical.Incidence.Matching.inside_card
#print axioms Nonclassical.Incidence.Matching.orthogonal_ray
#print axioms Nonclassical.Incidence.Matching.ray_lower
#print axioms Nonclassical.Incidence.Matching.ray_bound
#print axioms Nonclassical.Incidence.Matching.raysFor_le
#print axioms Nonclassical.Incidence.Matching.labeling
#print axioms Nonclassical.Incidence.Labeling.latin
#print axioms Nonclassical.Incidence.Labeling.bijective
#print axioms Nonclassical.Incidence.moved_card
#print axioms Nonclassical.Incidence.starts_bound
#print axioms Nonclassical.Incidence.IsPlan.ray_count
#print axioms Nonclassical.Incidence.Cut.visits
#print axioms Nonclassical.Incidence.IsPlan.pairing
#print axioms Nonclassical.Incidence.Pairing.plan
#print axioms Nonclassical.Incidence.Pairing.restrict
#print axioms Nonclassical.Incidence.Pairing.trim
#print axioms Nonclassical.Incidence.plan_of_sparse
#print axioms Nonclassical.Incidence.Change.orthonormal
#print axioms Nonclassical.Incidence.Change.new_ray
#print axioms Nonclassical.Incidence.IsPlan.switched_completion
#print axioms Nonclassical.Incidence.IsPlan.switched_encodes
#print axioms Nonclassical.Incidence.IsPlan.realize
#print axioms Nonclassical.Incidence.Completion.nonclassical_iff
#print axioms Nonclassical.Incidence.HasMatching.realize
#print axioms Nonclassical.Incidence.matching_one_iff
#print axioms Nonclassical.Incidence.sparse_structure
#print axioms Nonclassical.Incidence.spectrum_iff
#print axioms Nonclassical.Incidence.nonclassical_iff_cut
#print axioms Nonclassical.Incidence.Eight.counts
#print axioms Nonclassical.Incidence.Eight.spectrum
#print axioms Nonclassical.Incidence.Eight.admits_iff
#print axioms Nonclassical.Incidence.IsPlan.part_card
#print axioms Nonclassical.Incidence.IsPlan.complete_bipartite
#print axioms Nonclassical.Incidence.Uses.two_bases
#print axioms Nonclassical.Incidence.changes_of_basis
#print axioms Nonclassical.Incidence.admitting_iff
#print axioms Nonclassical.Incidence.family_spectrum
#print axioms Nonclassical.Incidence.Eight.Evidence.coverage
#print axioms Nonclassical.Incidence.Eight.Evidence.sparse
#print axioms Nonclassical.Incidence.Eight.Evidence.admits_iff_matching
#print axioms Nonclassical.Incidence.Eight.Evidence.count
#print axioms Nonclassical.Incidence.Eight.Evidence.spectrum
#print axioms Nonclassical.Incidence.Eight.Evidence.spectrum_of_four
#print axioms Nonclassical.outside_pair
#print axioms Nonclassical.fixed_completion
#print axioms Nonclassical.fixed_family
#print axioms Nonclassical.update_iff_completion
#print axioms Nonclassical.fixed_spectrum
#print axioms Nonclassical.fixed_nonclassical
#print axioms Nonclassical.Checks.transversal_check
#print axioms Nonclassical.Checks.cut_check
#print axioms Nonclassical.Checks.matching_check
#print axioms Nonclassical.Checks.realize_check
#print axioms Nonclassical.Checks.spectrum_check
#print axioms Nonclassical.Checks.count_check
#print axioms Nonclassical.Checks.bases_check
#print axioms Nonclassical.Checks.fixed_spectrum_check
#print axioms Nonclassical.Checks.family_spectrum_check
#print axioms Nonclassical.Incidence.Eight.Example.slope_inj
#print axioms Nonclassical.Incidence.Eight.Example.oa
#print axioms Nonclassical.Incidence.Eight.Example.plan
#print axioms Nonclassical.Incidence.Eight.Example.four
#print axioms Nonclassical.Incidence.Eight.Example.completion
#print axioms Nonclassical.Incidence.Eight.Example.family
#print axioms Nonclassical.Incidence.Eight.spectrum_of_sparse
#print axioms Nonclassical.Incidence.Eight.Evidence.all_counts
#print axioms Nonclassical.Incidence.Eight.attainable
#print axioms Nonclassical.Checks.attainable_check
#print axioms Nonclassical.Checks.witness_check
