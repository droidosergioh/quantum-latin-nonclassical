import Nonclassical.StrictSpectral
import Nonclassical.EightLocalChecks

/-! The binary obstruction, a second proof of t:strict, and the order-eight conclusion. -/

namespace Nonclassical.Checks
open Finset Incidence Incidence.Four

theorem binary_matrix_check (M : Matrix (Fin 7) (Fin 7) (ZMod 2))
    (alt : ∀ i, M i i = 0) (sym : M.transpose = M) (gram : M * M.transpose = 0) :
    ¬ Function.Injective (fun i => M i) := by
  apply Binary.impossible (Fintype.card_fin 7) M alt
  · intro i j
    exact congrArg (fun T => T j i) sym
  · intro i j
    have e := congrArg (fun T => T i j) gram
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.zero_apply] using e

theorem binary_construction_check (A : Fin 5 → Fin 8 × Fin 8 → Fin 8)
    (s : Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8)) (h : FlatData A s 2)
    (o : Fin 8 × Fin 8) :
    ∃ (f g : Fin 7 → Fin 8 × Fin 8) (M : Matrix (Fin 7) (Fin 7) (ZMod 2)),
      Function.Injective f ∧ Function.Injective g ∧
      (∀ i, A 1 (f i) = A 1 o ∧ A 0 (f i) ≠ A 0 o ∧ A 0 (g i) = A 0 o ∧ A 2 (f i) = A 2 (g i)) ∧
      (∀ i j, M i j = if ∀ k, A k (g j) ≠ A k (f i) then 1 else 0) ∧
      (∀ i, M i i = 0) ∧ M.transpose = M ∧ M * M.transpose = 0 ∧ Function.Injective (fun i => M i) := by
  have tight := tight_eight A s h
  obtain ⟨f,g,e⟩ := label_diagonal tight.oa o
  refine ⟨f,g,binary A f g,e.inj,e.bij,
    fun i => ⟨e.on_diag i,e.off i,mem_through.mp (e.onL i),e.columns i⟩,
    ?_,e.diag,?_,?_,e.distinct tight⟩
  · intro i j
    simp only [binary,Matrix.of_apply,mem_far]
  · ext i j
    exact e.sym tight j i
  · ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact e.orth tight i j

theorem order_eight_check (v : Fin 4 → Fin 8 × Fin 8 → EuclideanSpace ℂ (Fin 8))
    (h : Conditions v) :
    ∀ i r u, Set.range (fun c => Submodule.span ℂ {v i (r,c)}) =
      Set.range (fun c => Submodule.span ℂ {v i (u,c)}) := by
  have f := (family_iff v).mpr h
  exact fun i => (classical_iff_rows (f.square i)).mp
    (f.classical_labels_iff.mp (strict_eight_binary f) i)

theorem no_extremal_check {n t q : ℕ} (A : Fin (t+1) → Fin n × Fin n → Fin n)
    (s : Fin n × Fin n → EuclideanSpace ℂ (Fin n)) :
    ¬ Extremal A s q := fun h => no_tight_spectral ((extremal_check A s q).mpr h)

theorem strict_spectral_check {n t : ℕ}
    (v : Fin t → Fin n × Fin n → EuclideanSpace ℂ (Fin n)) (h : Conditions v)
    (one : ∃ (i : Fin t) (r u : Fin n),
      Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
      Set.range (fun c => Submodule.span ℂ {v i (u,c)})) :
    let b := n-t
    let q := ⌊Real.sqrt (b : ℝ)⌋₊
    t+2 < n ∧ (t : ℝ)/((b : ℝ)-2) ≤ max (q : ℝ) (((b : ℝ)-1)/q-1) ∧
      t^2 < b*(b-2)^2 := by
  intro b q
  unfold q
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact t_strict_spectral ((family_iff v).mpr h) one

end Nonclassical.Checks

#print axioms Nonclassical.Binary.det_four
#print axioms Nonclassical.Binary.alternating_low
#print axioms Nonclassical.Binary.row_encoding
#print axioms Nonclassical.Binary.impossible

#print axioms Nonclassical.Incidence.Four.Diagonal
#print axioms Nonclassical.Incidence.Four.label_diagonal
#print axioms Nonclassical.Incidence.Four.Diagonal.onL
#print axioms Nonclassical.Incidence.Four.Diagonal.miss
#print axioms Nonclassical.Incidence.Four.Diagonal.absent
#print axioms Nonclassical.Incidence.Four.Diagonal.swap_zero
#print axioms Nonclassical.Incidence.Four.Diagonal.sum_positions

#print axioms Nonclassical.Incidence.Four.binary
#print axioms Nonclassical.Incidence.Four.Diagonal.diag
#print axioms Nonclassical.Incidence.Four.Diagonal.sym
#print axioms Nonclassical.Incidence.Four.Diagonal.orth
#print axioms Nonclassical.Incidence.Four.Diagonal.distinct
#print axioms Nonclassical.Incidence.Four.binary_impossible
#print axioms Nonclassical.strict_eight_binary

#print axioms Nonclassical.no_tight_spectral
#print axioms Nonclassical.t_strict_spectral

#print axioms Nonclassical.Checks.binary_matrix_check
#print axioms Nonclassical.Checks.binary_construction_check
#print axioms Nonclassical.Checks.order_eight_check
#print axioms Nonclassical.Checks.no_extremal_check
#print axioms Nonclassical.Checks.strict_spectral_check
