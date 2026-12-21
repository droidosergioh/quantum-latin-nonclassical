module

public import Nonclassical.Coordinates

/-! # Weighted zero sums and the support of a product of two coefficients -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
open scoped TensorProduct
variable {n t : ℕ} {v : Family t n} {s : Square n} {i : Fin t}

/-- The function F associated with two cells in an output. -/
def crossTerm (s : Square n) (x y z : Cell n) : ℂ :=
  inner ℂ (s x) (s z) * inner ℂ (s z) (s y)

def shared (s : Square n) (x y : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun z => crossTerm s x y z ≠ 0)

lemma crossTerm_ne {x y z : Cell n} :
    crossTerm s x y z ≠ 0 ↔ mass s x z ≠ 0 ∧ mass s y z ≠ 0 := by
  rw [crossTerm, mul_ne_zero_iff, mass_ne, mass_ne]
  exact and_congr_right (fun _ => not_congr inner_eq_zero_symm)

lemma mem_shared {x y z : Cell n} :
    z ∈ shared s x y ↔ mass s x z ≠ 0 ∧ mass s y z ≠ 0 := by
  classical
  simp [shared, crossTerm_ne]

lemma complex_mass (s : Square n) (x z : Cell n) :
    (mass s x z : ℂ) = inner ℂ (s x) (s z) * inner ℂ (s z) (s x) := by
  rw [mass, overlap, Complex.ofReal_pow, ← Complex.conj_mul', inner_conj_symm, mul_comm]

/-- Resolve the inner product of two simple tensors on the product basis. -/
theorem weighted_zero (h : IsFamily v) {x y : Cell n} (ho : inner ℂ (v i x) (v i y) = 0)
    {j : Coord t} (hj : j ∈ competitors i) (u : Cell n) :
    ∑ z, (mass (coord v j) u z : ℂ) * crossTerm (v i) x y z = 0 := by
  obtain ⟨B,hB⟩ := h.coord_pair (mem_competitors.mp hj).symm
  have e := B.sum_inner_mul_inner (v i x ⊗ₜ[ℂ] coord v j u) (v i y ⊗ₜ[ℂ] coord v j u)
  rw [TensorProduct.inner_tmul, ho, zero_mul] at e
  rw [← e]
  apply sum_congr rfl
  intro z _
  rw [complex_mass, crossTerm, hB, TensorProduct.inner_tmul, TensorProduct.inner_tmul]
  simp only [coord]
  ring

namespace Sign
def negative (g : Cell n → ℝ) : Finset (Cell n) := univ.filter (fun z => g z < 0)

lemma mem_negative {g : Cell n → ℝ} {z : Cell n} :
    z ∈ negative g ↔ g z < 0 := by simp [negative]

/-- A positive cell must see at least one negative cell in every
competing coordinate. These cells are necessarily distinct. -/
lemma many_negative (h : IsFamily v) (i : Fin t) (g : Cell n → ℝ)
    (hg : ∀ j ∈ competitors i, ∀ u, ∑ z, mass (coord v j) u z * g z = 0)
    {u : Cell n} (hu : 0 < g u) : t + 1 ≤ (negative g).card := by
  have witness (j : Coord t) (hj : j ∈ competitors i) :
      ∃ z, g z < 0 ∧ mass (coord v j) u z ≠ 0 := by
    by_contra hn
    have nonneg (z : Cell n) (_ : z ∈ (univ : Finset (Cell n))) :
        0 ≤ mass (coord v j) u z * g z := by
      by_cases hz : mass (coord v j) u z = 0
      · rw [hz,zero_mul]
      exact mul_nonneg (mass_nonneg _ _ _) (le_of_not_gt (fun e => hn ⟨z,e,hz⟩))
    have pos := sum_pos' nonneg ⟨u,mem_univ _,by rw [h.coord_mass_self, one_mul]; exact hu⟩
    exact pos.ne' (hg j hj u)
  let : Nonempty (Cell n) := ⟨u⟩
  choose! f hf using witness
  rw [← card_competitors i]
  apply card_le_card_of_injOn f
  · intro j hj
    exact mem_negative.mpr (hf j hj).1
  · intro j hj k hk he
    by_contra ne
    have un : u ≠ f j := fun e => hu.not_ge ((congrArg g e).trans_le (hf j hj).1.le)
    have hz := h.coord_exclusive ne un (hf j hj).2
    exact (hf k hk).2 (he ▸ hz)

end Sign

/-- A nonzero F has support of size at least 2(t+1).
Rotate its value at a witness onto the positive real axis before taking
real parts. This treats real and imaginary values uniformly. -/
theorem shared_lower (h : IsFamily v) {x y : Cell n} (ho : inner ℂ (v i x) (v i y) = 0)
    (hn : (shared (v i) x y).Nonempty) : 2 * (t + 1) ≤ (shared (v i) x y).card := by
  obtain ⟨b,hb⟩ := hn
  let F := crossTerm (v i) x y
  let a := (starRingEnd ℂ) (F b)
  let g (z : Cell n) := (a * F z).re
  have ne : F b ≠ 0 := crossTerm_ne.mpr (mem_shared.mp hb)
  have gb : 0 < g b := by
    unfold g a
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]
    exact Complex.normSq_pos.mpr ne
  have hg (j) (hj : j ∈ competitors i) (u : Cell n) :
      ∑ z, mass (coord v j) u z * g z = 0 := by
    have e := congrArg (fun c : ℂ => (a * c).re) (weighted_zero h ho hj u)
    change (a * ∑ z, (mass (coord v j) u z : ℂ) * F z).re = (a * 0).re at e
    rw [mul_zero, Complex.zero_re, mul_sum, Complex.re_sum] at e
    rw [← e]
    apply sum_congr rfl
    intro z _
    rw [mul_left_comm a]
    simp [Complex.mul_re, g]
  have low := Sign.many_negative h i g hg gb
  have pos : 0 < (Sign.negative g).card := by omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  have hg' (j) (hj : j ∈ competitors i) (u : Cell n) :
      ∑ z, mass (coord v j) u z * (-g) z = 0 := by
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hg j hj u, neg_zero]
  have high := Sign.many_negative h i (-g) hg' (u := c)
    (neg_pos.mpr (Sign.mem_negative.mp hc))
  have dis : Disjoint (Sign.negative g) (Sign.negative (-g)) := by
    apply disjoint_left.mpr
    intro z hz hzn
    exact (Sign.mem_negative.mp hz).not_ge (neg_neg_iff_pos.mp (Sign.mem_negative.mp hzn)).le
  have sub : Sign.negative g ∪ Sign.negative (-g) ⊆ shared (v i) x y := by
    intro z hz
    apply mem_shared.mpr
    apply crossTerm_ne.mp
    intro zero
    have gz : g z = 0 := by simp [g, F, zero]
    rcases mem_union.mp hz with e | e
    · exact (Sign.mem_negative.mp e).ne gz
    · exact (Sign.mem_negative.mp e).ne (by simp [gz])
  have e := card_le_card sub
  rw [card_union_of_disjoint dis] at e
  omega

end Nonclassical
