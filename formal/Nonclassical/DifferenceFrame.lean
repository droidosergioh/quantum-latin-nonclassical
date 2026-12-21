module

public import Nonclassical.OrthogonalFrame

/-! # Complementary part of the neighbour frame for an adjacent pair -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x w y : Cell n}

/-- Neighbours of x that are different from w and collinear with w. -/
def side (A : Table (t+1) n) (x w : Cell n) := far A x \ insert w (far A w)

lemma mem_side : y ∈ side A x w ↔ y ∈ far A x ∧ y ≠ w ∧ y ∉ far A w := by
  simp [side]

/-- Remove the projection of the first vector onto the second. -/
def residualVec (s : Square n) (x w : Cell n) :=
  s x - inner ℂ (s w) (s x) • s w

lemma side_split (s : Square n) (adj : w ∈ far A x) :
    frame s (side A x w) = frame s (far A x) - proj (s w) - frame s (B A x w) := by
  have sub : insert w (B A x w) ⊆ far A x := insert_subset adj inter_subset_left
  have out : w ∉ B A x w := fun hw => far_ne (Nat.succ_pos _) (mem_B.mp hw).2 rfl
  have eq : side A x w = far A x \ insert w (B A x w) := by
    ext z
    simp only [side,mem_sdiff,mem_insert,mem_B]
    tauto
  rw [eq,frame,sum_sdiff_eq_sub sub,sum_insert out,sub_add_eq_sub_sub]
  rfl

namespace Tight
variable (h : Tight A s q)
include h

lemma side_card (adj : w ∈ far A x) :
    (side A x w).card = (t+1)*(q^2-1) := by
  have gap := h.gap
  have size := h.size
  have out : w ∉ B A x w := fun hw => far_ne (Nat.succ_pos _) (mem_B.mp hw).2 rfl
  have eq : side A x w = far A x \ insert w (B A x w) := by
    ext z
    simp only [side,mem_sdiff,mem_insert,mem_B]
    tauto
  have e := card_sdiff_add_card_eq_card (show insert w (B A x w) ⊆ far A x from
    insert_subset adj inter_subset_left)
  rw [← eq,card_insert_of_notMem out,h.adjacent_size adj,h.far_size] at e
  have low : 1 ≤ q^2 := by omega
  suffices (((side A x w).card : ℝ)) = ((t : ℝ)+1)*((q^2-1 : ℕ) : ℝ) by exact_mod_cast this
  have real : ((side A x w).card : ℝ) + ((q : ℝ)*((n-2 : ℕ) : ℝ)+1) =
      ((n-1 : ℕ) : ℝ)*(q : ℝ)^2 := by exact_mod_cast e
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),h.real_n,h.real_t] at real
  rw [Nat.cast_sub low,Nat.cast_one,Nat.cast_pow,h.real_t]
  norm_num at real
  linarith only [real]

/-- When acting on one cell, only its neighbours and its own projector survive. -/
lemma restrict_frame {S : Finset (Cell n)} (no : y ∉ S) :
    frame s S (s y) = frame s (S ∩ far A y) (s y) := by
  rw [frame_apply,frame_apply]
  symm
  apply sum_subset inter_subset_left
  intro z hz hn
  have orth := h.toFlat.ortho (show y ≠ z from fun e => no (e.symm ▸ hz))
    (fun hit => hn (mem_inter.mpr ⟨hz,hit⟩))
  rw [inner_eq_zero_symm.mp orth,zero_smul]

lemma restrict_in {S : Finset (Cell n)} (mem : x ∈ S) :
    frame s (S ∩ far A x) (s x) = frame s S (s x) - s x := by
  have no : x ∉ far A x := fun hit => far_ne (Nat.succ_pos _) hit rfl
  have e := h.restrict_frame (notMem_erase x S)
  rw [erase_inter,erase_eq_of_notMem (fun hz => no (mem_inter.mp hz).2),
    frame_erase _ mem,LinearMap.sub_apply,proj_apply,
    show inner ℂ (s x) (s x) = 1 by simp [h.comp.unit],one_smul] at e
  exact e.symm

lemma side_x (adj : w ∈ far A x) :
    frame s (side A x w) (s x) = ((t : ℂ) + 1) • residualVec s x w := by
  rw [side_split _ adj,LinearMap.sub_apply,LinearMap.sub_apply,B_symm,
    show B A w x = far A w ∩ far A x by rfl,h.restrict_in (far_symm.mp adj),
    h.adjacent,h.adjacent]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,proj_apply,
    show inner ℂ (s x) (s x) = 1 by simp [h.comp.unit],one_smul,residualVec]
  module

omit h in
lemma side_col (hy : y ∈ side A x w) : Collinear A w y :=
  (far_or_collinear (mem_side.mp hy).2.1.symm).resolve_left (mem_side.mp hy).2.2

/-- Swap the two centres by applying the triangle rule on the triple intersection. -/
lemma compare (adj : w ∈ far A x) (hy : y ∈ side A x w) :
    frame s (B A x w) (s y) = ((q : ℂ)*inner ℂ (s x) (s y)) •
      (frame s (B A w y) (s x) - s x) := by
  obtain ⟨yx,_,no⟩ := mem_side.mp hy
  have absent : y ∉ B A x w := fun e => no (mem_B.mp e).2
  have present : x ∈ B A w y := mem_B.mpr ⟨far_symm.mp adj,far_symm.mp yx⟩
  have equal : B A x w ∩ far A y = B A w y ∩ far A x := by
    ext
    simp only [mem_inter,mem_B]
    tauto
  rw [h.restrict_frame absent,← h.restrict_in present,equal,frame_apply,frame_apply,smul_sum]
  apply sum_congr rfl
  intro z hz
  obtain ⟨zw,zy⟩ := mem_B.mp (mem_inter.mp hz).1
  have eq := h.triangle (far_symm.mp zy)
    (mem_B.mpr ⟨far_symm.mp (mem_inter.mp hz).2,far_symm.mp yx⟩)
  rw [← eq,crossTerm,smul_smul]
  congr 1
  ring

lemma side_y (adj : w ∈ far A x) (hy : y ∈ side A x w) :
    frame s (side A x w) (s y) =
      ((q : ℂ)^2-q) • s y + ((q : ℂ)*((q : ℂ)^2-q)*inner ℂ (s x) (s y)) •
        residualVec s x w := by
  have p := h.comp.orthogonal (side_col hy)
  have m := h.toFlat.mass_product (mem_side.mp hy).1
  have coeff : (q : ℂ)*inner ℂ (s x) (s y) * (((q : ℂ)^2-q)*inner ℂ (s y) (s x)) =
      (q : ℂ)-1 := by linear_combination ((q : ℂ)-1)*m
  rw [side_split _ adj,LinearMap.sub_apply,LinearMap.sub_apply,h.compare adj hy,
    h.ortho (side_col hy),h.adjacent]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,proj_apply,p,
    zero_smul,sub_zero,smul_sub,smul_add,smul_smul,coeff,residualVec,h.complex_t]
  module

end Tight
end Nonclassical.Incidence
