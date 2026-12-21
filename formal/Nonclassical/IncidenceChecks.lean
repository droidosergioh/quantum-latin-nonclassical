import Nonclassical.CatalogueReduction
import Nonclassical.Checks

/-!
Independent statements for sec:rank. These use total functions on the
point set, ordinary line sums and expanded Hilbert-space hypotheses.
-/

namespace Nonclassical.Checks
open Finset Incidence
variable {d n p t u : ℕ}

def LinesFull (A : Fin d → Fin n × Fin n → Fin n)
    (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) : Prop :=
  (∀ z, ‖s z‖ = 1) ∧ ∀ j b, Full (fun z : {z // A j z = b} => s z.val)

theorem completion_check (A : Table d n) (s : Square n) :
    Completion A s ↔ LinesFull A s :=
  ⟨fun h => ⟨h.unit,fun j b => (basis_iff _).mp (h.basis (j,b))⟩,
   fun h => ⟨h.1,fun l => (basis_iff _).mpr (h.2 l.1 l.2)⟩⟩

/-- A raw form of the column condition and the line equations. -/
def Allowed (A : Fin d → Fin n × Fin n → Fin n) (x y z : Fin n × Fin n) : Prop :=
  ∀ j, A j z ≠ A j x ∧ A j z ≠ A j y

def ZeroLines {K : Type} [AddCommMonoid K]
    (A : Fin d → Fin n × Fin n → Fin n) (f : Fin n × Fin n → K) : Prop :=
  ∀ j b, ∑ z ∈ univ.filter (fun z => A j z = b), f z = 0

def TrivialKernel (K : Type) [AddCommMonoid K]
    (A : Fin d → Fin n × Fin n → Fin n) (x y : Fin n × Fin n) : Prop :=
  ∀ f : Fin n × Fin n → K, (∀ z, f z ≠ 0 → Allowed A x y z) → ZeroLines A f → f = 0

lemma allowed_check {A : Table d n} {x y z : Cell n} :
    z ∈ B A x y ↔ Allowed A x y z := by
  simp only [mem_B,mem_far,Allowed,forall_and]

theorem sizeB_check (hd : 2 ≤ d) (A : Fin d → Fin n × Fin n → Fin n)
    (projections : ∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z)))
    (x y : Fin n × Fin n) (ne : x ≠ y) (same : ∃ j, A j x = A j y) :
    {z | ∀ j, A j z ≠ A j x}.ncard = (n-1)*(n+1-d) ∧
    {z | ∀ j, A j z ≠ A j x ∧ A j z ≠ A j y}.ncard = (n-d)*(n-d+1) := by
  have farEq : {z | ∀ j, A j z ≠ A j x} = (↑(far A x) : Set (Cell n)) := by
    ext z
    exact mem_far.symm
  have bothEq : {z | ∀ j, A j z ≠ A j x ∧ A j z ≠ A j y} =
      (↑(B A x y) : Set (Cell n)) := by
    ext z
    exact allowed_check.symm
  rw [farEq,bothEq,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact ⟨IsOA.far_card projections hd x,IsOA.sizeB projections hd ⟨ne,same⟩⟩

theorem l_inc_check (A : Fin d → Fin n × Fin n → Fin n)
    (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : LinesFull A s)
    (x y : Fin n × Fin n) (ne : x ≠ y) (same : ∃ j, A j x = A j y) :
    (∀ z, inner ℂ (s x) (s z) * inner ℂ (s z) (s y) ≠ 0 →
      ∀ j, A j z ≠ A j x ∧ A j z ≠ A j y) ∧
    ∀ j b, ∑ z ∈ univ.filter (fun z => A j z = b),
      inner ℂ (s x) (s z) * inner ℂ (s z) (s y) = 0 := by
  have hc := (completion_check A s).mpr h
  have c : Collinear A x y := ⟨ne,same⟩
  exact ⟨fun _ hit => allowed_check.mp (hc.cross_mem c hit),
    fun j b => (hc.sum_cross_line x y (j,b)).trans (hc.orthogonal c)⟩

theorem kernel_check (K : Type) [Ring K] (A : Table d n) (x y : Cell n) :
    FullRank K A x y ↔ TrivialKernel K A x y := by
  constructor
  · intro test f support lines
    have off (z) (hz : z ∉ B A x y) : f z = 0 := by
      by_contra nf
      exact hz (allowed_check.mpr (support z nf))
    have kernel : (over K A x y).mulVec (fun z => f z.val) = 0 :=
      funext fun l => (mulVec_line f off l).trans (lines l.1 l.2)
    have vanish : (fun z : ↥(B A x y) => f z.val) = 0 :=
      test (kernel.trans (Matrix.mulVec_zero _).symm)
    funext z
    by_cases hz : z ∈ B A x y
    · exact congrFun vanish ⟨z,hz⟩
    · exact off z hz
  · intro test v w eq
    let f (z : Cell n) : K := if hz : z ∈ B A x y then (v - w) ⟨z,hz⟩ else 0
    have off (z) (hz : z ∉ B A x y) : f z = 0 := by simp [f,hz]
    have extn : (fun z : ↥(B A x y) => f z.val) = v - w := by
      funext z
      simp [f,z.property]
    have zero := test f (fun z he => allowed_check.mp (by
      by_contra hz
      exact he (off z hz))) (by
        intro j b
        change ∑ z ∈ line A (j,b), f z = 0
        rw [← mulVec_line _ off,extn,Matrix.mulVec_sub,eq,sub_self]
        rfl)
    apply sub_eq_zero.mp
    rw [← extn,zero]
    rfl

theorem mod_injective_check {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℤ)
    (prime : Nat.Prime p)
    (test : Function.Injective (fun w : J → ZMod p => fun i =>
      ∑ j, (M i j : ZMod p) * w j)) :
    Function.Injective (fun w : J → ℂ => fun i => ∑ j, (M i j : ℂ) * w j) := by
  have : Fact (Nat.Prime p) := ⟨prime⟩
  exact complex_injective_of_mod M (p := p) test

theorem minor_check {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (prime : Nat.Prime p) :
    Function.Injective (fun w : J → ZMod p => fun i =>
      ∑ j, (M i j : ZMod p) * w j) ↔
      ∃ r : J → I, Function.Injective r ∧ ¬ (p : ℤ) ∣ (M.submatrix r id).det := by
  have : Fact (Nat.Prime p) := ⟨prime⟩
  apply (injective_mod_iff_minor (p := p) M).trans
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,r.injective,h⟩
  · rintro ⟨r,inj,h⟩
    exact ⟨⟨r,inj⟩,h⟩

def SingleLine (p d n : ℕ) : Prop :=
  ∀ A : Fin d → Fin n × Fin n → Fin n,
    (∀ j k, j ≠ k → Function.Bijective (fun z => (A j z,A k z))) →
    ∃ j b, ∀ x y, A j x = b → A j y = b → x ≠ y → TrivialKernel (ZMod p) A x y

theorem rank_test_check : RankTest p d n ↔ SingleLine p d n := by
  constructor
  · intro test A oa
    obtain ⟨l,h⟩ := test A oa
    refine ⟨l.1,l.2,fun x y hx hy ne => ?_⟩
    rcases h x (mem_line.mpr hx) y (mem_line.mpr hy) ne with xy | yx
    · exact (kernel_check _ _ _ _).mp xy
    · intro f support
      exact (kernel_check _ _ _ _).mp yx f (fun z hz j => (support z hz j).symm)
  · intro test A oa
    obtain ⟨j,b,h⟩ := test A oa
    exact ⟨(j,b),fun x hx y hy ne => Or.inl ((kernel_check _ _ _ _).mpr
      (h x y (mem_line.mp hx) (mem_line.mp hy) ne))⟩

theorem one_line_check (A : Table d n) (s : Square n) (h : LinesFull A s)
    (j : Fin d) (b : Fin n)
    (test : ∀ x y, A j x = b → A j y = b → x ≠ y → TrivialKernel ℂ A x y) :
    ∃ (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (L : Fin n × Fin n → Fin n) (a : Fin n × Fin n → ℂ),
      (∀ j b, Function.Bijective (fun z : {z // A j z = b} => L z.val)) ∧
      (∀ z, ‖a z‖ = 1) ∧ ∀ z, U (s z) = a z • EuclideanSpace.single (L z) (1 : ℂ) := by
  have c := (completion_check A s).mpr h
  have hb := l_inc_based c (l := (j,b)) (fun x hx y hy ne =>
    Or.inl ((kernel_check _ _ _ _).mpr (test x y (mem_line.mp hx) (mem_line.mp hy) ne)))
  obtain ⟨B,L,a,bij,unit,he⟩ := c.realize hb
  refine ⟨B.repr,L,a,fun k c => bij (k,c),unit,fun z => ?_⟩
  rw [he z,LinearIsometryEquiv.map_smul,B.repr_self]

theorem rank_reduction_check
    (param : (n = 7 ∧ t = 3) ∨ (n = 8 ∧ t = 4) ∨ (n = 9 ∧ t = 4))
    (le : t ≤ u) (v : Fin u → Fin n × Fin n → EuclideanSpace ℂ (Fin n))
    (h : Conditions v) (test : SingleLine 5 (t+1) n) :
    ∃ (U : Fin u → EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (L : Fin u → Fin n × Fin n → Fin n) (a : Fin u → Fin n × Fin n → ℂ),
      (∀ i r, Function.Bijective (fun c => L i (r,c))) ∧
      (∀ i c, Function.Bijective (fun r => L i (r,c))) ∧
      (∀ i j, i ≠ j → Function.Bijective (fun x => (L i x,L j x))) ∧
      (∀ i x, ‖a i x‖ = 1) ∧
      ∀ i x, U i (v i x) = a i x • EuclideanSpace.single (L i x) (1 : ℂ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨B,L,a,he,hp⟩ :=
    rank_reduction_ge param le ((family_iff v).mpr h) (rank_test_check.mpr test)
  refine ⟨fun i => (B i).repr,L,a,fun i => (he i).latin.row,fun i => (he i).latin.col,
    hp,fun i => (he i).phase,fun i x => ?_⟩
  rw [(he i).entry x,LinearIsometryEquiv.map_smul,(B i).repr_self]

theorem catalogue_check {k : ℕ} (R : Fin k → Table d n)
    (count : Nat.card (Species d n) ≤ k)
    (oa : ∀ i j m, j ≠ m → Function.Bijective (fun z => (R i j z,R i m z)))
    (distinct : Function.Injective (fun i => signature (R i)))
    (j : Fin d) (b : Fin n)
    (test : ∀ i x y, R i j x = b → R i j y = b → x ≠ y →
      TrivialKernel (ZMod 5) (R i) x y) : SingleLine 5 d n := by
  apply rank_test_check.mp
  apply rankTest_of_records R oa distinct count (j,b)
  intro i x hx y hy ne
  exact Or.inl ((kernel_check _ _ _ _).mpr (test i x y (mem_line.mp hx) (mem_line.mp hy) ne))

end Nonclassical.Checks

#print axioms Nonclassical.Incidence.injective_iff_left_inverse
#print axioms Nonclassical.Incidence.lift_injective
#print axioms Nonclassical.Incidence.complex_injective_of_mod
#print axioms Nonclassical.Incidence.mulVec_line
#print axioms Nonclassical.Incidence.l_inc
#print axioms Nonclassical.Incidence.IsOA.far_card
#print axioms Nonclassical.Incidence.IsOA.far_on_line
#print axioms Nonclassical.Incidence.IsOA.sizeB
#print axioms Nonclassical.Incidence.IsOA.dimensions
#print axioms Nonclassical.Incidence.based_iff_classical
#print axioms Nonclassical.Incidence.Completion.realize
#print axioms Nonclassical.Incidence.l_inc_based
#print axioms Nonclassical.Incidence.Pass.classical
#print axioms Nonclassical.Incidence.rankTestDecidable
#print axioms Nonclassical.LabelsOutside.array
#print axioms Nonclassical.IsFamily.array_of_others
#print axioms Nonclassical.IsFamily.classical_of_rank
#print axioms Nonclassical.rank_obstruction
#print axioms Nonclassical.rank_reduction
#print axioms Nonclassical.rank_reduction_ge
#print axioms Nonclassical.rank_reduction_set
#print axioms Nonclassical.small_of_three_tests
#print axioms Nonclassical.Incidence.Completion.to_family
#print axioms Nonclassical.Incidence.completion_iff_family
#print axioms Nonclassical.Incidence.Relabel.oa
#print axioms Nonclassical.Incidence.Relabel.pull
#print axioms Nonclassical.Incidence.Relabel.entry
#print axioms Nonclassical.Incidence.Relabel.pass
#print axioms Nonclassical.Incidence.species_eq
#print axioms Nonclassical.Incidence.finite_species
#print axioms Nonclassical.Incidence.covers_of_count
#print axioms Nonclassical.Incidence.Relabel.signature_eq
#print axioms Nonclassical.Incidence.covers_of_records
#print axioms Nonclassical.Incidence.rankTest_of_records
#print axioms Nonclassical.Incidence.fullRank_iff_left_inverse
#print axioms Nonclassical.Incidence.Catalogue.rankTest
#print axioms Nonclassical.catalogue_reduction
#print axioms Nonclassical.Checks.completion_check
#print axioms Nonclassical.Checks.allowed_check
#print axioms Nonclassical.Checks.sizeB_check
#print axioms Nonclassical.Checks.l_inc_check
#print axioms Nonclassical.Checks.kernel_check
#print axioms Nonclassical.Checks.mod_injective_check
#print axioms Nonclassical.Checks.rank_test_check
#print axioms Nonclassical.Checks.one_line_check
#print axioms Nonclassical.Checks.rank_reduction_check
#print axioms Nonclassical.Checks.catalogue_check
#print axioms Nonclassical.Incidence.maximal_minor
#print axioms Nonclassical.Incidence.rank_le_of_minors
#print axioms Nonclassical.Incidence.rank_cast_le
#print axioms Nonclassical.Incidence.rank_charZero
#print axioms Nonclassical.Incidence.SmallMinors.rank_eq
#print axioms Nonclassical.Incidence.injective_iff_rank
#print axioms Nonclassical.Incidence.injective_iff_minor
#print axioms Nonclassical.Incidence.injective_mod_iff_minor
#print axioms Nonclassical.Incidence.complex_via_minor
#print axioms Nonclassical.Incidence.fullRank_iff_pivots
#print axioms Nonclassical.Incidence.pass_iff_pivots
#print axioms Nonclassical.Checks.minor_check
