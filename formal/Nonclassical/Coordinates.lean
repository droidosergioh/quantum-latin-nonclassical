module

public import Nonclassical.Plane

/-!
# The competing coordinates

Adjoin row and column labels as standard basis vectors. All distinct
coordinates have an orthonormal basis of cellwise tensor products.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
open scoped TensorProduct
variable {n t : ℕ} {v : Family t n}

abbrev Coord (t : ℕ) := Fin t ⊕ Bool

def coord (v : Family t n) : Coord t → Square n
  | .inl i => v i
  | .inr true => fun z => EuclideanSpace.basisFun (Fin n) ℂ z.1
  | .inr false => fun z => EuclideanSpace.basisFun (Fin n) ℂ z.2

def competitors (i : Fin t) : Finset (Coord t) := univ.erase (.inl i)

lemma mem_competitors {j : Coord t} {i : Fin t} : j ∈ competitors i ↔ j ≠ .inl i := by
  simp [competitors]

lemma card_competitors (i : Fin t) : (competitors i).card = t + 1 := by
  rw [competitors, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool]
  omega

lemma coord_row_inner (v : Family t n) (x z : Cell n) :
    inner ℂ (coord v (.inr true) x) (coord v (.inr true) z) =
      if x.1 = z.1 then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal x.1 z.1

lemma coord_col_inner (v : Family t n) (x z : Cell n) :
    inner ℂ (coord v (.inr false) x) (coord v (.inr false) z) =
      if x.2 = z.2 then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal x.2 z.2

lemma coord_row_mass (v : Family t n) (x z : Cell n) :
    mass (coord v (.inr true)) x z = if x.1 = z.1 then 1 else 0 := by
  by_cases he : x.1 = z.1 <;> simp [mass, overlap, coord_row_inner, he]

lemma coord_col_mass (v : Family t n) (x z : Cell n) :
    mass (coord v (.inr false)) x z = if x.2 = z.2 then 1 else 0 := by
  by_cases he : x.2 = z.2 <;> simp [mass, overlap, coord_col_inner, he]

lemma sum_coord_mass (v : Family t n) (i : Fin t) (x z : Cell n) :
    ∑ j ∈ competitors i, mass (coord v j) x z = otherMass v i x z := by
  rw [competitors, sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type,
    Fintype.sum_bool, coord_row_mass, coord_col_mass, otherMass, sum_erase_eq_sub (mem_univ i)]
  simp only [coord]
  ring

lemma mass_symm (s : Square n) (x y : Cell n) : mass s x y = mass s y x := by
  rw [mass, mass, overlap_symm]

lemma mass_one_iff_ray {s : Square n} (hs : ∀ x, ‖s x‖ = 1) (x z : Cell n) :
    mass s x z = 1 ↔ ray (s x) = ray (s z) := by
  have nz (y : Cell n) := norm_ne_zero_iff.mp ((hs y).trans_ne one_ne_zero)
  rw [ray_eq_iff, ← norm_inner_eq_norm_iff (nz x) (nz z), hs, hs, mul_one]
  simpa only [mass, overlap, one_pow] using (sq_eq_sq₀ (overlap_nonneg s x z) zero_le_one)

namespace IsFamily
variable (h : IsFamily v)
include h

lemma coord_unit (j : Coord t) (x : Cell n) : ‖coord v j x‖ = 1 := by
  rcases j with i | b
  · exact (h.square i).unit x
  · cases b
    · exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.norm_eq_one x.2
    · exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.norm_eq_one x.1

lemma coord_mass_self (j : Coord t) (x : Cell n) : mass (coord v j) x x = 1 :=
  (mass_one_iff_ray (h.coord_unit j) x x).mpr rfl

lemma coord_mass_le (j : Coord t) (x z : Cell n) : mass (coord v j) x z ≤ 1 := by
  have e := norm_inner_le_norm (𝕜 := ℂ) (coord v j x) (coord v j z)
  rw [h.coord_unit, h.coord_unit, mul_one] at e
  simpa only [mass, overlap, one_pow] using (sq_le_sq₀ (overlap_nonneg (coord v j) x z) zero_le_one).mpr e

theorem coord_weight (j : Coord t) (u : Space n) :
    ∑ z, weight (coord v j) u z = n * ‖u‖ ^ 2 := by
  rcases j with i | b
  · exact (h.square i).total_weight u
  · have e := (EuclideanSpace.basisFun (Fin n) ℂ).sum_sq_norm_inner_left u
    rw [Fintype.sum_prod_type]
    cases b
    · simp only [coord,weight,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    · rw [sum_comm]
      simp only [coord,weight,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma coord_total (j : Coord t) (x : Cell n) : ∑ z, mass (coord v j) x z = n := by
  change ∑ z, weight (coord v j) (coord v j x) z = n
  rw [h.coord_weight, h.coord_unit, one_pow, mul_one]

private lemma incompatible {j k : Coord t} (hne : j ≠ k) {x z : Cell n} (hz : x ≠ z)
    (hj : inner ℂ (coord v j x) (coord v j z) ≠ 0)
    (hk : inner ℂ (coord v k x) (coord v k z) ≠ 0) : False := by
  have row : inner ℂ (coord v (.inr true) x) (coord v (.inr true) z) ≠ 0 → x.1 = z.1 := by
    rw [coord_row_inner]
    exact fun hn => by_contra (fun he => hn (ite_eq_right he))
  have col : inner ℂ (coord v (.inr false) x) (coord v (.inr false) z) ≠ 0 → x.2 = z.2 := by
    rw [coord_col_inner]
    exact fun hn => by_contra (fun he => hn (ite_eq_right he))
  rcases j with i | b <;> rcases k with l | c
  · exact hk ((h.pair i l (fun e => hne (congrArg Sum.inl e))).exclusive hz hj)
  · cases c
    · exact hj ((h.square i).along_col hz (col hk))
    · exact hj ((h.square i).along_row hz (row hk))
  · cases b
    · exact hk ((h.square l).along_col hz (col hj))
    · exact hk ((h.square l).along_row hz (row hj))
  · cases b <;> cases c
    · exact hne rfl
    · exact hz (Prod.ext (row hk) (col hj))
    · exact hz (Prod.ext (row hj) (col hk))
    · exact hne rfl

theorem coord_pair {j k : Coord t} (hne : j ≠ k) : IsOrthogonal (coord v j) (coord v k) := by
  have on : Orthonormal ℂ (fun x => coord v j x ⊗ₜ[ℂ] coord v k x) := by
    rw [orthonormal_iff_ite]
    intro x z
    rw [TensorProduct.inner_tmul]
    split
    · subst z
      simp [h.coord_unit]
    · rename_i hz
      by_contra hn
      exact h.incompatible hne hz (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Module.finrank_tensorProduct]; simp [Cell, Space])
  exact ⟨OrthonormalBasis.mk on full.ge, OrthonormalBasis.coe_mk on full.ge⟩

/-- Both identities (mass) for arbitrary unit vectors and all coordinates. -/
theorem coord_parseval {j k : Coord t} (hne : j ≠ k) {u w : Space n}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (∑ z, weight (coord v j) u z) = n ∧
      (∑ z, weight (coord v j) u z * weight (coord v k) w z) = 1 := by
  rw [h.coord_weight, (h.coord_pair hne).joint_weight, hu, hw, one_pow, mul_one, mul_one]
  exact ⟨rfl,rfl⟩

lemma coord_joint {j k : Coord t} (hne : j ≠ k) (x y : Cell n) :
    ∑ z, mass (coord v j) x z * mass (coord v k) y z = 1 :=
  (h.coord_parseval hne (h.coord_unit j x) (h.coord_unit k y)).2

lemma coord_exclusive {j k : Coord t} (hne : j ≠ k) {x z : Cell n} (hz : x ≠ z)
    (hj : mass (coord v j) x z ≠ 0) : mass (coord v k) x z = 0 := by
  have e := (h.coord_pair hne).exclusive hz (mass_ne.mp hj)
  simp [mass, overlap, e]

end IsFamily

/-- For outputs the alternative comes from the angle bound. For a row
or column coordinate all squared overlaps are zero or one. -/
theorem IsFamily.coord_angle (h : IsFamily v) (j : Coord t) (x y : Cell n) :
    mass (coord v j) x y = 1 ∨
    mass (coord v j) x y ≤ (((n : ℝ) - t - 2) / t) ^ 2 := by
  rcases j with i | b
  · change mass (v i) x y = 1 ∨ mass (v i) x y ≤ _
    by_cases hd : ray (v i x) = ray (v i y)
    · exact Or.inl ((mass_one_iff_ray (h.square i).unit x y).mpr hd)
    right
    by_cases he : inner ℂ (v i x) (v i y) = 0
    · simpa [mass, overlap, he] using (sq_nonneg (((n : ℝ) - t - 2) / t))
    obtain ⟨hp,hu⟩ := angle h i x y hd he
    exact (sq_le_sq₀ hp.le (hp.le.trans hu)).mpr hu
  · cases b
    · rw [coord_col_mass]
      split
      · exact Or.inl rfl
      · exact Or.inr (sq_nonneg _)
    · rw [coord_row_mass]
      split
      · exact Or.inl rfl
      · exact Or.inr (sq_nonneg _)

end Nonclassical
