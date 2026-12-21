import Nonclassical

/-!
Extra statement checks. These are separate from the proof and import it.
Here the basis conditions are written using orthonormality and full span,
and the ray sets are written using complex linear spans of singletons.
-/

namespace Nonclassical.Checks
open scoped TensorProduct

variable {n t : ℕ}

def Full {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f : I → V) : Prop :=
  Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤

lemma basis_iff {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : I → V) : IsBasis f ↔ Full f := by
  constructor
  · rintro ⟨B,rfl⟩
    refine ⟨B.orthonormal, ?_⟩
    simpa only [OrthonormalBasis.coe_toBasis] using B.toBasis.span_eq
  · rintro ⟨ho,hs⟩
    exact ⟨OrthonormalBasis.mk ho hs.ge, OrthonormalBasis.coe_mk ho hs.ge⟩

variable (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n))

def Conditions : Prop :=
  (∀ i r, Full (fun c => v i (r,c))) ∧
  (∀ i c, Full (fun r => v i (r,c))) ∧
  (∀ i j, i ≠ j → Full (fun x =>
    (TensorProduct.tmul ℂ (v i x) (v j x) :
      EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin n))))

theorem family_iff : IsFamily v ↔ Conditions v := by
  constructor
  · intro h
    exact ⟨fun i r => (basis_iff _).mp ((h.square i).row r),
      fun i c => (basis_iff _).mp ((h.square i).col c),
      fun i j hij => (basis_iff _).mp (h.pair i j hij)⟩
  · rintro ⟨rows,cols,pairs⟩
    exact ⟨fun i => ⟨fun r => (basis_iff _).mpr (rows i r),
      fun c => (basis_iff _).mpr (cols i c)⟩,
      fun i j hij => (basis_iff _).mpr (pairs i j hij)⟩

theorem upper_check (ht : 0 < t) (h : Conditions v)
    (one : ∃ (i : Fin t) (r s : Fin n),
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (s,c)})) :
    t + 2 < n ∧ t ^ 2 ≤ (n - t) * (n - t - 2) ^ 2 :=
  upper ht ((family_iff v).mpr h) one

theorem angle_check (h : Conditions v) (i : Fin t) (x y : Fin n × Fin n)
    (hd : Submodule.span ℂ {v i x} ≠ Submodule.span ℂ {v i y})
    (hne : inner ℂ (v i x) (v i y) ≠ 0) :
    0 < ‖inner ℂ (v i x) (v i y)‖ ∧
    ‖inner ℂ (v i x) (v i y)‖ ≤ ((n : ℝ) - t - 2) / t :=
  angle ((family_iff v).mpr h) i x y hd hne

/-- Expanded simultaneous conclusion. Each output gets a single unitary,
and every ordered pair of symbols occurs once for each pair of outputs. -/
theorem problem16_check (hn : n = 3 ∨ 5 ≤ n)
    (w : Fin (n - 3) → Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : Conditions w) :
    ∃ (U : Fin (n - 3) → EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (L : Fin (n - 3) → Fin n × Fin n → Fin n) (a : Fin (n - 3) → Fin n × Fin n → ℂ),
      (∀ i r, Function.Bijective (fun c => L i (r,c))) ∧
      (∀ i c, Function.Bijective (fun r => L i (r,c))) ∧
      (∀ i j, i ≠ j → Function.Bijective (fun x => (L i x, L j x))) ∧
      (∀ i x, ‖a i x‖ = 1) ∧
      ∀ i x, U i (w i x) = a i x • EuclideanSpace.single (L i x) (1 : ℂ) := by
  obtain ⟨B,L,a,he,hp⟩ := problem16_labels hn ((family_iff w).mpr h)
  refine ⟨fun i => (B i).repr,L,a,fun i => (he i).latin.row,fun i => (he i).latin.col,
    hp,fun i => (he i).phase,fun i x => ?_⟩
  rw [(he i).entry x, LinearIsometryEquiv.map_smul, (B i).repr_self]

end Nonclassical.Checks

#print axioms Nonclassical.angle
#print axioms Nonclassical.angle_set
#print axioms Nonclassical.upper
#print axioms Nonclassical.upper_set
#print axioms Nonclassical.nonclassical_iff_two
#print axioms Nonclassical.upper_of_two_projections
#print axioms Nonclassical.gap_bound
#print axioms Nonclassical.Checks.upper_check
#print axioms Nonclassical.Checks.angle_check
#print axioms Nonclassical.classical_iff
#print axioms Nonclassical.classical_iff_unitary
#print axioms Nonclassical.problem16
#print axioms Nonclassical.problem16_three
#print axioms Nonclassical.problem16_set
#print axioms Nonclassical.problem16_labels
#print axioms Nonclassical.Checks.problem16_check
