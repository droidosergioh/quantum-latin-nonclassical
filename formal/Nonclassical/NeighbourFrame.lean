module

public import Nonclassical.FrameOperators

/-! # The neighbour frame and the common neighbours of an orthogonal pair -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {n t q : ℕ} {A : Table (t+1) n} {s : Square n} {x y z w : Cell n}

lemma frame_erase (s : Square n) {S : Finset (Cell n)} (hx : x ∈ S) :
    frame s (S.erase x) = frame s S - proj (s x) :=
  sum_erase_eq_sub hx

/-- All lines through a point, counted without their common centre. -/
theorem Completion.neighbours (h : Completion A s) (oa : IsOA A) (x : Cell n) :
    frame s (far A x) =
      ((n : ℂ) - t - 1) • (1 : Operator n) + (t : ℂ) • proj (s x) := by
  let T (j : Fin (t+1)) := (line A (j,A j x)).erase x
  have dis : (↑(univ : Finset (Fin (t+1))) : Set _).PairwiseDisjoint T := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro z hj hk
    exact (mem_erase.mp hj).1 (oa.eq_of_two ne (mem_through.mp (mem_erase.mp hj).2)
      (mem_through.mp (mem_erase.mp hk).2))
  have union : univ.biUnion T = univ.erase x \ far A x := by
    ext z
    simp [T,mem_through,mem_far,← exists_and_left]
  have sub : far A x ⊆ univ.erase x := fun z hz =>
    mem_erase.mpr ⟨(far_ne (Nat.succ_pos _) hz).symm,mem_univ _⟩
  have each (j) (_ : j ∈ (univ : Finset (Fin (t+1)))) :
      frame s (T j) = 1 - proj (s x) := by
    unfold T
    rw [frame_erase _ (mem_through.mpr rfl),h.frame_line]
  have e : frame s (univ.biUnion T) = ∑ j, frame s (T j) := sum_biUnion dis
  rw [union,sum_congr rfl each,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one] at e
  have split : frame s (univ.erase x \ far A x) =
      frame s (univ.erase x) - frame s (far A x) := sum_sdiff_eq_sub sub
  rw [split,frame_erase _ (mem_univ x),h.frame_all (0 : Fin (t+1))] at e
  rw [show frame s (far A x) =
    (n : ℂ) • (1 : Operator n) - proj (s x) - ((t : ℂ)+1) • (1 - proj (s x)) by
      rw [← e,sub_sub_cancel]]
  module

namespace Tight
variable (h : Tight A s q)
include h

theorem adjacent (x : Cell n) :
    frame s (far A x) =
      ((q : ℂ)^2 - 1) • (1 : Operator n) + (t : ℂ) • proj (s x) := by
  rw [h.comp.neighbours h.oa,h.complex_n,add_sub_cancel_left]

lemma eval_adjacent (x y z : Cell n) :
    ∑ w ∈ far A z, crossTerm s x y w =
      ((q : ℂ)^2 - 1) * inner ℂ (s x) (s y) + t * crossTerm s x y z := by
  rw [← eval_frame,h.adjacent,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    LinearMap.smul_apply,proj_apply,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right,crossTerm]
  ring

lemma phase_pair (hz : z ∈ B A x y) (hw : w ∈ B A x y) (zw : w ∈ far A z) :
    crossTerm s x y w = crossTerm s x y z := by
  obtain ⟨zx,zy⟩ := mem_B.mp hz
  obtain ⟨wx,wy⟩ := mem_B.mp hw
  have a := h.triangle wx (mem_B.mpr ⟨zx,far_symm.mp zw⟩)
  have b := h.triangle (far_symm.mp wy) (mem_B.mpr ⟨far_symm.mp zw,zy⟩)
  have c := h.toFlat.mass_product zw
  rw [crossTerm,← a,← b,crossTerm,crossTerm,crossTerm]
  linear_combination (inner ℂ (s x) (s z) * inner ℂ (s z) (s y)) * c

theorem degree (col : Collinear A x y) (hz : z ∈ B A x y) :
    (B A x y ∩ far A z).card = t := by
  have e : ∑ w ∈ B A x y ∩ far A z, crossTerm s x y w =
      ∑ w ∈ far A z, crossTerm s x y w :=
    sum_subset inter_subset_right fun _ hw hn =>
      not_ne_iff.mp (fun hit => hn (mem_inter.mpr ⟨h.comp.cross_mem col hit,hw⟩))
  rw [h.eval_adjacent,h.comp.orthogonal col,mul_zero,zero_add,
    sum_congr rfl (fun w hw => h.phase_pair hz (mem_inter.mp hw).1 (mem_inter.mp hw).2),
    sum_const,nsmul_eq_mul] at e
  exact_mod_cast mul_right_cancel₀ (h.toFlat.both hz) e

lemma diagonal_frame (S : Finset (Cell n)) (x : Cell n) :
    (q : ℂ)^2 * inner ℂ (s x) (frame s S (s x)) =
      (S ∩ far A x).card + if x ∈ S then (q : ℂ)^2 else 0 := by
  have each (z) (_ : z ∈ S) :
      (q : ℂ)^2 * crossTerm s x x z =
        (if z ∈ far A x then (1 : ℂ) else 0) + (if x = z then (q : ℂ)^2 else 0) := by
    by_cases ne : x = z
    · subst z
      have no : x ∉ far A x := fun e => far_ne (Nat.succ_pos _) e rfl
      simp [crossTerm,no,h.comp.unit]
    by_cases hz : z ∈ far A x
    · rw [ite_eq_left hz,ite_eq_right ne,add_zero,crossTerm,h.toFlat.mass_product hz]
    · rw [ite_eq_right hz,ite_eq_right ne,zero_add,crossTerm,h.toFlat.ortho ne hz,
        zero_mul,mul_zero]
  rw [eval_frame,mul_sum,sum_congr rfl each,sum_add_distrib,sum_boole,filter_mem_eq_inter,
    sum_ite_eq]

lemma diag_on_B (col : Collinear A x y) (hz : z ∈ B A x y) :
    (q : ℂ)^2 * inner ℂ (s z) (frame s (B A x y) (s z)) = t + (q : ℂ)^2 := by
  rw [h.diagonal_frame,h.degree col hz,ite_eq_left hz]

lemma diag_at_end (col : Collinear A x y) :
    inner ℂ (s x) (frame s (B A x y) (s x)) = (q : ℂ)^2 - 1 := by
  have np := h.pos
  have no : x ∉ B A x y := fun e => far_ne (Nat.succ_pos _) (mem_B.mp e).1 rfl
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (q : ℂ) ≠ 0 by exact_mod_cast np.ne'))
  rw [h.diagonal_frame,ite_eq_right no,add_zero,inter_eq_left.mpr (show B A x y ⊆ far A x from
    inter_subset_left),h.orthogonal_size col,Nat.cast_mul,Nat.cast_sub (pow_pos np _),
    Nat.cast_one,Nat.cast_pow,mul_comm]

lemma trace_sq (col : Collinear A x y) :
    LinearMap.trace ℂ (Space n) (frame s (B A x y) * frame s (B A x y)) =
      (n : ℂ) * ((q : ℂ)^2-1) := by
  have np := h.pos
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (q : ℂ) ≠ 0 by exact_mod_cast np.ne'))
  rw [trace_apply_frame,mul_sum,sum_congr rfl (fun _ hz => h.diag_on_B col hz),
    sum_const,nsmul_eq_mul,h.orthogonal_size col,Nat.cast_mul,Nat.cast_sub (pow_pos np _),
    Nat.cast_one,Nat.cast_pow,h.complex_n]
  ring

end Tight
end Nonclassical.Incidence
