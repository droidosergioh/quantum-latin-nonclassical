module

public import Nonclassical.StrictSets
public import Nonclassical.EightWitness

/-! # The exact order-eight maximum

Optional connection to the earlier constructive lower bound. An indexed
family with a nonclassical member has exactly as many distinct squares as
output indices. The same extremum therefore holds for sets.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n}

theorem IsFamily.separation (h : IsFamily v) (hn : 2 ≤ n) {i j : Fin t} (ne : i ≠ j) :
    ∃ x y : Cell n, inner ℂ (v i x) (v i y) ≠ 0 ∧ inner ℂ (v j x) (v j y) = 0 := by
  let r : Fin n := ⟨0,by omega⟩
  let p : Fin n := ⟨1,by omega⟩
  obtain ⟨a,ha⟩ := (h.square i).support_nonempty (r,r) p
  have diff : (r,r) ≠ (p,a) := fun e => absurd
    (congrArg Fin.val (congrArg Prod.fst e)) (by decide : (0 : ℕ) ≠ 1)
  exact ⟨(r,r),(p,a),mem_support.mp ha,(h.pair i j ne).exclusive diff (mem_support.mp ha)⟩

/-- Distinct outputs cannot even agree up to a single unitary and cell
factors with the same grid positions. -/
theorem IsFamily.no_unitary_match (h : IsFamily v) (hn : 2 ≤ n) {i j : Fin t} (ne : i ≠ j)
    (U : Space n ≃ₗᵢ[ℂ] Space n) (a : Cell n → ℂ) :
    ¬ ∀ x, U (v i x) = a x • v j x := by
  intro matchAll
  obtain ⟨x,y,nz,zero⟩ := h.separation hn ne
  apply nz
  rw [← U.inner_map_map,matchAll x,matchAll y,inner_smul_left,inner_smul_right,
    zero,mul_zero,mul_zero]

theorem IsFamily.distinct_outputs (h : IsFamily v) (hn : 2 ≤ n) : Function.Injective v := by
  intro i j eq
  by_contra ne
  obtain ⟨x,y,nz,zero⟩ := h.separation hn ne
  exact nz (by rw [eq,zero])

/-- Attainable sizes when at least one output is nonclassical. -/
def nonclassicalSizes (n : ℕ) : Set ℕ :=
  {t | ∃ v : Family t n, IsFamily v ∧ ∃ i, IsNonclassical (v i)}

theorem sizes_iff_set :
    t ∈ nonclassicalSizes n ↔
      ∃ S : Set (Square n), S.encard = t ∧ (∀ a ∈ S, IsSquare a) ∧
        S.Pairwise IsOrthogonal ∧ ∃ a ∈ S, IsNonclassical a := by
  constructor
  · rintro ⟨v,h,i,nc⟩
    have gap := (upper i.pos h ⟨i,nc⟩).1
    have inj := h.distinct_outputs (by omega)
    refine ⟨Set.range v,?_,?_,?_,v i,Set.mem_range_self i,nc⟩
    · rw [← (Set.finite_range v).cast_ncard_eq,Set.ncard_range_of_injective inj,Nat.card_fin]
    · rintro a ⟨j,rfl⟩
      exact h.square j
    · rintro a ⟨j,rfl⟩ b ⟨k,rfl⟩ ne
      exact h.pair j k (fun e => ne (congrArg v e))
  · rintro ⟨S,card,hs,hp,a,ha,nc⟩
    have fin := finite_of_nonclassical hs hp ⟨a,ha,nc⟩
    have size : S.ncard = t := by rw [Set.ncard_def,card,ENat.toNat_natCast]
    have pos := (Set.ncard_pos fin).mpr (show S.Nonempty from ⟨a,ha⟩)
    obtain ⟨w,i,h,e⟩ := family_of_member (pos.trans_eq size) size hs hp ha
    exact ⟨w,h,i,by rw [e]; exact nc⟩

theorem eight_sizes (t : ℕ) : t ∈ nonclassicalSizes 8 ↔ 0 < t ∧ t ≤ 3 := by
  constructor
  · rintro ⟨v,h,i,nc⟩
    refine ⟨i.pos,?_⟩
    by_contra! big
    have labels := four_deficit_ge_eight h (by decide) (by omega)
    exact (classical_iff (h.square i)).mp (h.classical_labels_iff.mp labels i) nc
  · rintro ⟨pos,le⟩
    obtain ⟨v,h,_,nc,_⟩ := Incidence.Eight.attainable 0 4 (by decide) (by decide)
    obtain ⟨w,i,g,e⟩ := h.retaining pos le 0
    exact ⟨w,g,i,by rw [e]; exact nc⟩

theorem eight_maximum : IsGreatest (nonclassicalSizes 8) 3 :=
  ⟨(eight_sizes 3).mpr (by decide),fun t ht => ((eight_sizes t).mp ht).2⟩

end Nonclassical
