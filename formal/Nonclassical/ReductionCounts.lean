module

public import Nonclassical.Simultaneous

/-!
# An independent count for the two-repetition case

This proves the manuscript's global count, separately from the local
row argument. At order nine an intersection of two full transversals
would leave at most 32 simultaneous singleton cells, while the
multiplicity bounds give at least 36.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i j : Fin t} {s : Square n}

def jointCells (v : Family t n) (i j : Fin t) : Finset (Cell n) :=
  univ \ (fullCells (v i) ∪ fullCells (v j))

lemma mem_jointCells {x : Cell n} :
    x ∈ jointCells v i j ↔ mult (v i) x ≠ n ∧ mult (v j) x ≠ n := by
  simp [jointCells,mem_fullCells]

lemma IsSquare.count_full (hs : IsSquare s) (r : Fin n) :
    (fullCells s).card = (fullRays s).card * n := by
  rw [hs.fullCells_eq r,card_biUnion (hs.full_disjoint r),hs.fullRays_card r]
  exact sum_const_nat (fun _ hc => mem_fullCols.mp hc)

namespace IsFamily
variable (h : IsFamily v)
include h

/-- Pair the full cells with the ordered pairs of full lines. -/
theorem count_both (ne : i ≠ j) :
    (fullCells (v i) ∩ fullCells (v j)).card =
    (fullRays (v i)).card * (fullRays (v j)).card := by
  rw [← card_product]
  apply card_bij (fun z _ => (ray (v i z),ray (v j z)))
  · intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_product.mpr ⟨mem_fullRays.mpr ⟨z,mem_fullCells.mp a,rfl⟩,
      mem_fullRays.mpr ⟨z,mem_fullCells.mp b,rfl⟩⟩
  · intro x _ y _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    by_contra diff
    exact (h.square j).inner_ne_of_ray_eq b
      ((h.pair i j ne).exclusive diff ((h.square i).inner_ne_of_ray_eq a))
  · rintro ⟨U,V⟩ hUV
    obtain ⟨hu,hv⟩ := mem_product.mp hUV
    obtain ⟨x,hx,ex⟩ := mem_fullRays.mp hu
    obtain ⟨y,hy,ey⟩ := mem_fullRays.mp hv
    obtain ⟨z,⟨a,b⟩,_⟩ := h.full_intersection ne hx hy
    have e := mem_occ.mp a
    have f := mem_occ.mp b
    exact ⟨z,mem_inter.mpr ⟨mem_fullCells.mpr ((mult_eq e).symm.trans hx),
      mem_fullCells.mpr ((mult_eq f).symm.trans hy)⟩,
      Prod.ext (e.symm.trans ex) (f.symm.trans ey)⟩

theorem joint_count (hn : 0 < n) (ne : i ≠ j) :
    (jointCells v i j).card =
      (n - (fullRays (v i)).card) * (n - (fullRays (v j)).card) := by
  let r : Fin n := ⟨0,hn⟩
  have cap (k : Fin t) : (fullRays (v k)).card ≤ n := by
    rw [(h.square k).fullRays_card r]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have both := card_union_add_card_inter (fullCells (v i)) (fullCells (v j))
  rw [h.count_both ne, (h.square i).count_full r,(h.square j).count_full r] at both
  have all := card_sdiff_add_card_eq_card (subset_univ (fullCells (v i) ∪ fullCells (v j)))
  change (jointCells v i j).card + _ = _ at all
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at all
  have e : (jointCells v i j).card +
      ((fullRays (v i)).card * n + (fullRays (v j)).card * n) =
      n * n + (fullRays (v i)).card * (fullRays (v j)).card := by
    rw [← both,← add_assoc, all]
  have cast : ((jointCells v i j).card : ℝ) +
      ((fullRays (v i)).card * (n : ℝ) + (fullRays (v j)).card * (n : ℝ)) =
      (n : ℝ) * n + ((fullRays (v i)).card : ℝ) * (fullRays (v j)).card := by
    exact_mod_cast e
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_sub (cap i), Nat.cast_sub (cap j)]
  linarith only [cast]

lemma coord_mult_le (k : Coord t) (y : Cell n) : mult (coord v k) y ≤ n := by
  have e := sum_le_sum_of_subset_of_nonneg (f := mass (coord v k) y)
    (subset_univ (occ (coord v k) y)) (fun _ _ _ => mass_nonneg _ _ _)
  rw [h.coord_total,sum_congr rfl (fun z hz =>
    (mass_one_iff_ray (h.coord_unit k) y z).mpr (mem_occ.mp hz))] at e
  simpa [mult] using e

/-- At most |D|(n-1) other cells share a ray with y in some coordinate
of D. A coordinate need not be classical for this upper bound. -/
lemma matching_bound (D : Finset (Coord t)) (y : Cell n) :
    (D.biUnion (fun k => (occ (coord v k) y).erase y)).card ≤ D.card * (n - 1) := by
  refine card_biUnion_le.trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k _
  rw [card_erase_of_mem (self_occ _ _)]
  exact Nat.sub_le_sub_right (h.coord_mult_le k y) 1

end IsFamily

namespace Nine
variable {v : Family 4 9} {i j : Fin 4} (h : IsFamily v)
include h

theorem joint_lower_36 (ne : i ≠ j) (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) :
    36 ≤ (jointCells v i j).card := by
  rw [h.joint_count (by decide) ne]
  have ci := full_nine h i hi
  have cj := full_nine h j hj
  exact Nat.mul_le_mul (by omega : 6 ≤ 9 - (fullRays (v i)).card)
    (by omega : 6 ≤ 9 - (fullRays (v j)).card)

theorem joint_upper_32 (ne : i ≠ j) {y : Cell 9}
    (yi : mult (v i) y = 9) (yj : mult (v j) y = 9) :
    (jointCells v i j).card ≤ 32 := by
  let D := (competitors i).erase (Sum.inl j)
  have size : D.card = 4 := by
    have mem : Sum.inl j ∈ competitors i :=
      mem_competitors.mpr (fun e => ne (Sum.inl.inj e.symm))
    unfold D
    rw [card_erase_of_mem mem,card_competitors]
  have cap := h.matching_bound D y
  rw [size] at cap
  refine le_trans (card_le_card ?_) cap
  intro x hx
  obtain ⟨a,b⟩ := mem_jointCells.mp hx
  have diff : x ≠ y := by rintro rfl; exact a yi
  have xi := (multiplicity_nine h i x).resolve_right a
  have xj := (multiplicity_nine h j x).resolve_right b
  apply mem_biUnion.mpr
  by_cases hr : y.1 = x.1
  · have mem : Sum.inr true ∈ D := by simp [D,mem_competitors]
    exact ⟨.inr true,mem,mem_erase.mpr ⟨diff,mem_occ.mpr (by simp [coord,hr])⟩⟩
  by_cases hc : y.2 = x.2
  · have mem : Sum.inr false ∈ D := by simp [D,mem_competitors]
    exact ⟨.inr false,mem,mem_erase.mpr ⟨diff,mem_occ.mpr (by simp [coord,hc])⟩⟩
  obtain ⟨_,_,other,cover⟩ := simultaneous h ne xi xj hr
  obtain ⟨k,hk,_⟩ := cover y.2 hc
  have ki : k ≠ i := by
    rintro rfl
    exact mass_ne.mpr (mem_support.mp hk)
      ((h.square k).full_zero (by omega : mult (v k) x < 9) yi)
  have kj : k ≠ j := by
    rintro rfl
    exact mass_ne.mpr (mem_support.mp hk)
      ((h.square k).full_zero (by omega : mult (v k) x < 9) yj)
  have mem : Sum.inl k ∈ D := by simp [D,mem_competitors,ki,kj]
  have eq := (h.square k).ray_of_one (other k (mem_rest.mpr ⟨ki,kj⟩)) hk
  exact ⟨.inl k,mem,mem_erase.mpr ⟨diff,mem_occ.mpr eq.symm⟩⟩

/-- Global proof of the first repetition dichotomy in p:reduce. -/
theorem one_without_full (ne : i ≠ j) (hi : IsNonclassical (v i)) (hj : IsNonclassical (v j)) :
    (fullRays (v i)).card = 0 ∨ (fullRays (v j)).card = 0 := by
  by_contra! both
  obtain ⟨y,yj,full⟩ := choose_full h ne (Nat.pos_of_ne_zero both.2)
  have low := joint_lower_36 h ne hi hj
  have high := joint_upper_32 h ne (full (Nat.pos_of_ne_zero both.1)) yj
  omega

end Nine

end Nonclassical
