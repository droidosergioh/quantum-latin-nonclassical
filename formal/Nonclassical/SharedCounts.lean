module

public import Nonclassical.TwoOutputs
public import Nonclassical.RankReduction
public import Nonclassical.IncidenceSize

/-! # The common-position estimate of sec:strict -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i : Fin t} {x y z : Cell n}

/-- Include the endpoints separately when counting the simultaneous zero set. -/
def common (v : Family t n) (i : Fin t) (x y : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun z => x ≠ z ∧ y ≠ z ∧ otherMass v i x z = 0 ∧ otherMass v i y z = 0)

lemma mem_common : z ∈ common v i x y ↔
    x ≠ z ∧ y ≠ z ∧ otherMass v i x z = 0 ∧ otherMass v i y z = 0 := by
  classical
  simp [common]

namespace Strict

def mixed (v : Family t n) (i : Fin t) (x y z : Cell n) : ℝ :=
  ∑ j ∈ competitors i, ∑ k ∈ (competitors i).erase j,
    mass (coord v j) x z * mass (coord v k) y z

lemma mixed_nonneg : 0 ≤ mixed v i x y z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _)

variable (h : IsFamily v)
include h

lemma mixed_sum (i : Fin t) (x y : Cell n) :
    ∑ z, mixed v i x y z = ((t : ℝ) + 1) * t := by
  unfold mixed
  rw [sum_comm]
  have e (j) (hj : j ∈ competitors i) :
      ∑ z, ∑ k ∈ (competitors i).erase j,
        mass (coord v j) x z * mass (coord v k) y z = t := by
    rw [sum_comm,sum_congr rfl (fun k hk =>
      h.coord_joint (mem_erase.mp hk).1.symm x y),sum_const,card_erase_of_mem hj,
      card_competitors,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl e,sum_const,card_competitors,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma other_sum (i : Fin t) (x : Cell n) :
    ∑ z, otherMass v i x z = ((t : ℝ) + 1) * n := by
  simp only [← sum_coord_mass]
  rw [sum_comm]
  simp [h.coord_total,card_competitors]

lemma chosen (ne : x ≠ z) (pos : otherMass v i x z ≠ 0) :
    ∃ j ∈ competitors i, otherMass v i x z = mass (coord v j) x z := by
  rw [← sum_coord_mass] at pos ⊢
  obtain ⟨j,hj,hit⟩ := exists_ne_zero_of_sum_ne_zero pos
  exact ⟨j,hj,sum_eq_single_of_mem j hj (fun _ _ hk => h.coord_exclusive hk.symm ne hit)⟩

lemma budget (ne : x ≠ y) (hit : inner ℂ (v i x) (v i y) ≠ 0)
    (hx : x ≠ z) (hy : y ≠ z) :
    otherMass v i x z + otherMass v i y z ≤ 1 + mixed v i x y z := by
  have a := h.otherMass_le i hx
  have b := h.otherMass_le i hy
  have p := mixed_nonneg (v := v) (i := i) (x := x) (y := y) (z := z)
  by_cases u : otherMass v i x z = 0
  · linarith only [u,b,p]
  by_cases w : otherMass v i y z = 0
  · linarith only [w,a,p]
  obtain ⟨j,hj,ej⟩ := chosen h hx u
  obtain ⟨k,hk,ek⟩ := chosen h hy w
  by_cases eq : j = k
  · subst k
    have orth : inner ℂ (coord v j x) (coord v j y) = 0 :=
      (h.coord_pair (mem_competitors.mp hj).symm).exclusive ne hit
    let f : Bool → Space n := fun r => if r then coord v j x else coord v j y
    have on : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro r s
      cases r <;> cases s <;> simp [f,h.coord_unit,orth,inner_eq_zero_symm.mp orth]
    have le := on.sum_inner_products_le (s := univ) (coord v j z)
    rw [ej,ek]
    rw [h.coord_unit,one_pow] at le
    apply le_trans _ (le_add_of_nonneg_right p)
    simpa [f,mass,overlap] using le
  · have m : otherMass v i x z * otherMass v i y z ≤ mixed v i x y z := by
      rw [ej,ek]
      apply le_trans _ (single_le_sum (s := competitors i)
        (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _)) hj)
      exact single_le_sum (fun _ _ => mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _))
        (mem_erase.mpr ⟨Ne.symm eq,hk⟩)
    linarith only [m,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma point (ne : x ≠ y) (hit : inner ℂ (v i x) (v i y) ≠ 0) (z : Cell n) :
    (if z ∈ common v i x y then (1 : ℝ) else 0) ≤
      1 - otherMass v i x z - otherMass v i y z + mixed v i x y z +
      (if x = z then (t : ℝ) else 0) + (if y = z then (t : ℝ) else 0) := by
  have p := mixed_nonneg (v := v) (i := i) (x := x) (y := y) (z := z)
  by_cases hx : x = z
  · subst z
    have other := h.otherMass_zero i ne.symm (fun e => hit (inner_eq_zero_symm.mp e))
    simp only [mem_common,ne.symm,ne_eq,not_true_eq_false,false_and,ite_false,ite_true,
      h.otherMass_self,other]
    linarith only [p]
  by_cases hy : y = z
  · subst z
    simp only [mem_common,ne,ne_eq,not_true_eq_false,and_false,false_and,ite_false,ite_true,
      h.otherMass_self,h.otherMass_zero i ne hit]
    linarith only [p]
  rw [ite_eq_right hx,ite_eq_right hy]
  split
  · rename_i hz
    obtain ⟨_,_,u,w⟩ := mem_common.mp hz
    linarith only [u,w,p]
  · linarith only [budget h ne hit hx hy]

end Strict

theorem IsFamily.common_bound (h : IsFamily v) (gap : t + 2 ≤ n) (ne : x ≠ y)
    (hit : inner ℂ (v i x) (v i y) ≠ 0) :
    (common v i x y).card ≤ (n-2) + (n-t-1)*(n-t-2) := by
  have e := sum_le_sum (s := univ) (fun z _ => Strict.point h ne hit z)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,sum_sub_distrib,sum_add_distrib,
    Strict.mixed_sum h,Strict.other_sum h,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Cell,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at e
  have claim : ((common v i x y).card : ℝ) ≤
      ((n-2 : ℕ) : ℝ) + ((n-t-1 : ℕ) : ℝ) * ((n-t-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 1 ≤ n-t),
      Nat.cast_sub (by omega : 2 ≤ n-t),Nat.cast_sub (by omega : t ≤ n)]
    norm_num
    linarith only [e]
  exact_mod_cast claim

theorem IsFamily.shared_bound (h : IsFamily v) (gap : t + 2 ≤ n) (ne : x ≠ y)
    (hit : inner ℂ (v i x) (v i y) ≠ 0) :
    (shared (v i) x y).card ≤ n + (n-t-1)*(n-t-2) := by
  have sub : shared (v i) x y ⊆ insert x (insert y (common v i x y)) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_shared.mp hz
    by_cases hx : x = z
    · exact mem_insert.mpr (.inl hx.symm)
    by_cases hy : y = z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl hy.symm)))
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_common.mpr
      ⟨hx,hy,h.otherMass_zero i hx (mass_ne.mp a),h.otherMass_zero i hy (mass_ne.mp b)⟩))))
  have e := (card_le_card sub).trans (card_insert_le _ _)
  have f := card_insert_le y (common v i x y)
  have g := h.common_bound gap ne hit
  omega

end Nonclassical
