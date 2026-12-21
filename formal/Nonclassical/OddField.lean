module

public import Nonclassical.OddSlopes
public import Nonclassical.SwitchCatalogue

/-!
# Odd prime powers

The entry at (x,y) has coefficient ψ(yk) on nonzero square frequencies k
and ψ(xk) on the other frequencies. Rescale to unit length. The coefficient
at zero fixes the phase before rescaling.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.FieldLines
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n d : ℕ}

def raw (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) : Space n :=
  WithLp.toLp 2 (fun i => ψ (phi (e z.1) (e z.2) (e i)))

theorem first (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) :
    raw e ψ z (e.symm 0) = 1 := by
  change ψ (phi _ _ (e (e.symm 0))) = 1
  rw [e.apply_symm_apply,phi_zero,ψ.map_zero_eq_one]

theorem raw_nz (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) : raw e ψ z ≠ 0 := by
  intro eq
  have t := first e ψ z
  rw [eq] at t
  exact zero_ne_one t

def normalized (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) : Space n :=
  ((‖raw e ψ z‖ : ℂ)⁻¹) • raw e ψ z

theorem unit (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) : ‖normalized e ψ z‖ = 1 := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_nz e ψ z))

theorem same_ray (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) :
    ray (raw e ψ z) = ray (normalized e ψ z) := by
  apply (ray_eq_iff _ _).mpr
  exact ⟨_,inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (raw_nz e ψ z))),rfl⟩

theorem maximal (h : ringChar K ≠ 2) (e : Fin n ≃ K) (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1) :
    rayCount (normalized e ψ) = n^2 := by
  have inj : Function.Injective (fun z => ray (normalized e ψ z)) := by
    intro z w eq
    change ray (normalized e ψ z) = ray (normalized e ψ w) at eq
    rw [← same_ray,← same_ray] at eq
    obtain ⟨a,_,ha⟩ := (ray_eq_iff _ _).mp eq
    have coeff (i : Fin n) : raw e ψ w i = a * raw e ψ z i := by rw [ha]; rfl
    have one := coeff (e.symm 0)
    rw [first,first,mul_one] at one
    have all (k : K) : ψ (phi (e w.1 - e z.1) (e w.2 - e z.2) k) = 1 := by
      have t := coeff (e.symm k)
      rw [← one,one_mul] at t
      change ψ (phi _ _ (e (e.symm k))) = ψ (phi _ _ (e (e.symm k))) at t
      rw [e.apply_symm_apply] at t
      rw [← phi_difference,ψ.map_sub_eq_div,t]
      exact div_self (norm_ne_zero_iff.mp ((ψ.norm_apply _).trans_ne one_ne_zero))
    obtain ⟨x,y⟩ := phi_separates h ψ nontriv _ _ all
    exact Prod.ext (e.injective (sub_eq_zero.mp x).symm) (e.injective (sub_eq_zero.mp y).symm)
  rw [rayCount,Set.ncard_range_of_injective inj]
  simp [Cell,pow_two]

omit [DecidableEq K] in
lemma add_conj (ψ : AddChar K ℂ) (a b : K) : ψ b * star (ψ a) = ψ (b-a) := by
  rw [ψ.map_sub_eq_div,div_eq_mul_inv,Complex.inv_def,Complex.normSq_eq_norm_sq,ψ.norm_apply]
  simp

theorem orthogonal (e : Fin n ≃ K) (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1)
    (m : Fin d → K) (good : ∀ i, quadraticChar K (m i) = 1)
    {z w : Cell n} (col : Collinear (lines e m) z w) :
    inner ℂ (normalized e ψ z) (normalized e ψ w) = 0 := by
  obtain ⟨ne,j,hj⟩ := col
  have eq := congrArg e hj
  rw [read,read] at eq
  have dy : e w.2 - e z.2 = m j * (e w.1 - e z.1) := by linear_combination -eq
  have dx : e w.1 - e z.1 ≠ 0 := by
    intro h
    rw [h,mul_zero] at dy
    exact ne (Prod.ext (e.injective (sub_eq_zero.mp h).symm) (e.injective (sub_eq_zero.mp dy).symm))
  let p := Equiv.ofBijective _ (part_perm (good j))
  let q := e.trans (p.trans (Equiv.mulLeft₀ _ dx))
  have no : ψ ≠ 0 := fun h => nontriv (by rw [h]; rfl)
  have sum : ∑ i, ψ (q i) = 0 :=
    (q.sum_comp ψ).trans (AddChar.sum_eq_zero_iff_ne_zero.mpr no)
  have raw_orth : inner ℂ (raw e ψ z) (raw e ψ w) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    refine Eq.trans (sum_congr rfl ?_) sum
    intro i _
    change ψ (phi (e w.1) (e w.2) (e i)) * star (ψ (phi (e z.1) (e z.2) (e i))) = _
    rw [add_conj,phi_difference,dy,phi_line]
    rfl
  rw [normalized,normalized,inner_smul_left,inner_smul_right,raw_orth,mul_zero,mul_zero]

theorem odd_completion (h : ringChar K ≠ 2) (size : Fintype.card K = n) :
    ∃ (A : Table (n/2) n) (s : Square n), IsOA A ∧ Completion A s ∧ rayCount s = n^2 := by
  let e := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := K))
  obtain ⟨m,hm,good⟩ := slope_list _ ((square_count h).trans (congrArg (· / 2) size))
  let A := lines e m
  refine ⟨A,normalized e ψ,oa e hm,⟨unit e ψ,fun l => ?_⟩,maximal h e ψ hψ⟩
  have on : Orthonormal ℂ (fun z : Fiber A l => normalized e ψ z.val) := by
    refine ⟨fun z => unit e ψ z.val,?_⟩
    intro z w ne
    exact orthogonal e ψ hψ m (fun i => (mem_filter.mp (good i)).2)
      ⟨mt Subtype.ext ne,l.1,z.property.trans w.property.symm⟩
  have count := Fintype.card_congr (Equiv.ofBijective _ (transversals e m l))
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa [Space,A] using count)
  exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

end Nonclassical.Incidence.FieldLines
