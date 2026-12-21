module

public import Nonclassical.RoundingRows

/-! # The rounding assertion of t:strict and the parameters of possible equality -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i : Fin t} {x y : Cell n} {s : Square n}

namespace Strict

lemma maximum (hs : IsSquare s) (nc : IsNonclassical s) :
    ∃ x y, ray (s x) ≠ ray (s y) ∧ inner ℂ (s x) (s y) ≠ 0 ∧
      ∀ a b, ray (s a) ≠ ray (s b) → overlap s a b ≤ overlap s x y := by
  classical
  obtain ⟨z,r,miss⟩ := (nonclassical_iff_missing s).mp nc
  obtain ⟨c,hc⟩ := hs.support_nonempty z r
  let S := univ.filter (fun p : Cell n × Cell n => ray (s p.1) ≠ ray (s p.2))
  have hz : (z,(r,c)) ∈ S := mem_filter.mpr ⟨mem_univ _,miss c⟩
  obtain ⟨⟨x,y⟩,h,bound⟩ := exists_max_image S (fun p => overlap s p.1 p.2) ⟨_,hz⟩
  have pos : 0 < overlap s z (r,c) := norm_pos_iff.mpr (mem_support.mp hc)
  exact ⟨x,y,(mem_filter.mp h).2,norm_pos_iff.mp (pos.trans_le (bound _ hz)),
    fun a b ne => bound (a,b) (mem_filter.mpr ⟨mem_univ _,ne⟩)⟩

lemma lower_count (hs : IsSquare s) (nx : mult s x = 1) (ny : mult s y = 1)
    (hit : inner ℂ (s x) (s y) ≠ 0)
    (best : ∀ a b, ray (s a) ≠ ray (s b) → overlap s a b ≤ overlap s x y)
    {q : ℕ} (small : q * overlap s x y < 1) :
    n + q*(n-2) ≤ (shared s x y).card := by
  let U := (univ : Finset (Fin n)) \ {x.1,y.1}
  have size : n-2 ≤ U.card := by
    have e := card_sdiff_add_card_eq_card (subset_univ ({x.1,y.1} : Finset (Fin n)))
    rw [card_univ,Fintype.card_fin] at e
    have f := card_insert_le x.1 ({y.1} : Finset _)
    rw [card_singleton] at f
    unfold U
    omega
  have each (r) (_ : r ∈ (univ : Finset (Fin n))) :
      1 + (if r ∈ U then q else 0) ≤ (onRow s x y r).card := by
    split
    · rename_i hr
      have diff := (mem_sdiff.mp hr).2
      simp only [mem_insert,mem_singleton,not_or] at diff
      rw [Nat.add_comm]
      apply row_many hs small hit
      intro c _
      rw [norm_cross,sq]
      have a : x ≠ (r,c) := fun e => diff.1 (congrArg Prod.fst e.symm)
      have b : y ≠ (r,c) := fun e => diff.2 (congrArg Prod.fst e.symm)
      exact mul_le_mul (best _ _ (single_diff nx a)) (best _ _ (single_diff ny b))
        (overlap_nonneg _ _ _) (overlap_nonneg _ _ _)
    · exact row_pos hs hit _
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,
    Nat.mul_comm U.card,count_rows] at e
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q size) n) e

lemma sqrt_interval (b : ℕ) :
    b.sqrt^2 ≤ b ∧ b ≤ b.sqrt^2 + 2*b.sqrt := by
  have le := Nat.sqrt_le b
  have lt := Nat.lt_succ_sqrt b
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at lt
  rw [sq]
  omega

/-- The nontrivial branch forces the second, entirely integral, inequality. -/
theorem round_second (h : IsFamily v) (nc : IsNonclassical (v i))
    {q : ℕ} (lo : 2 ≤ q) (hi : n-t ≤ q^2+2*q) (big : q*(n-t-2) < t) :
    q*(n-2) ≤ (n-t-1)*(n-t-2) := by
  have gap := (upper i.pos h ⟨i,nc⟩).1
  have alt := one_or_full h i gap lo hi big
  obtain ⟨x,y,ne,hit,best⟩ := maximum (h.square i) nc
  have sx := single (h.square i) alt ne.symm (fun e => hit (inner_eq_zero_symm.mp e))
  have sy := single (h.square i) alt ne hit
  have tpos : 0 < (t : ℝ) := by exact_mod_cast i.pos
  have second : (q : ℝ) * (n - (t : ℝ) - 2) < t := by
    have e : (q : ℝ) * ((n-t-2 : ℕ) : ℝ) < t := by exact_mod_cast big
    rw [Nat.cast_sub (by omega : 2 ≤ n-t),Nat.cast_sub (by omega : t ≤ n)] at e
    norm_num at e
    exact e
  have small : q * overlap (v i) x y < 1 := by
    apply lt_of_mul_lt_mul_right _ tpos.le
    rw [mul_assoc,one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (angle_mul h i x y ne hit)
      (Nat.cast_nonneg _)) second
  have diff : x ≠ y := fun e => ne (by rw [e])
  exact Nat.le_of_add_le_add_left ((lower_count (h.square i) sx sy hit best small).trans
    (h.shared_bound gap.le diff hit))

lemma enough (gap : t+2 < n) (le : t^2 ≤ (n-t)*(n-t-2)^2)
    (big : (n-t).sqrt*(n-t-2) < t) : 2 ≤ (n-t).sqrt := by
  apply Nat.le_sqrt.mpr
  by_contra! no
  rw [show n-t = 3 by omega] at le big
  have b : Nat.sqrt 3 = 1 := by
    have := (Nat.sqrt_lt (m := 3) (n := 2)).mpr (by decide)
    have := (Nat.le_sqrt (m := 1) (n := 3)).mpr (by decide)
    omega
  rw [b] at big
  norm_num at big le
  have := Nat.pow_le_pow_left (show 2 ≤ t by omega) 2
  omega

end Strict

theorem rounding_nat (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    let b := n-t
    let q := b.sqrt
    t ≤ q*(b-2) ∨ q*(n-2) ≤ (b-1)*(b-2) := by
  obtain ⟨i,hi⟩ := nc
  obtain ⟨gap,le⟩ := upper i.pos h ⟨i,hi⟩
  by_cases small : t ≤ (n-t).sqrt*(n-t-2)
  · exact Or.inl small
  have big := lt_of_not_ge small
  exact Or.inr (Strict.round_second h hi (Strict.enough gap le big)
    (Strict.sqrt_interval _).2 big)

theorem rounding (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i)) :
    let b := n-t
    let q := b.sqrt
    (t : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ) - 1) / q - 1) := by
  intro b q
  obtain ⟨i,hi⟩ := nc
  have gap := (upper i.pos h ⟨i,hi⟩).1
  have large : 2 < b := by unfold b; omega
  have pos : 0 < (b : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast large)
  have qp : 0 < (q : ℝ) := by exact_mod_cast (show 1 ≤ q from Nat.le_sqrt.mpr (by omega))
  apply (div_le_iff₀ pos).mpr
  rw [max_mul_of_nonneg _ _ pos.le]
  have sub : ((b-2 : ℕ) : ℝ) = b - (2 : ℝ) := by
    rw [Nat.cast_sub large.le]; norm_num
  rcases rounding_nat h ⟨i,hi⟩ with sm | le
  · apply le_max_of_le_left
    rw [← sub]
    exact_mod_cast sm
  apply le_max_of_le_right
  have l : (q : ℝ)*((n-2 : ℕ) : ℝ) ≤ ((b-1 : ℕ) : ℝ)*((b-2 : ℕ) : ℝ) := by
    exact_mod_cast le
  rw [sub,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,show n-2 = t+(b-2) by
    unfold b; omega,Nat.cast_add,sub] at l
  apply le_of_mul_le_mul_left _ qp
  rw [← mul_assoc,mul_sub (q : ℝ),mul_div_cancel₀ _ qp.ne']
  linarith only [l]

namespace Strict

/-- Above the first threshold the second branch excludes equality outright. -/
lemma second_strict {b q : ℕ} (pos : 0 < q) (gap : 2 < b) (hi : b ≤ q^2+2*q)
    (lo : q^2 < b) (le : q*(t+(b-2)) ≤ (b-1)*(b-2)) :
    t^2 < b*(b-2)^2 := by
  have qle : q+1 ≤ b := by nlinarith
  have a : (b-1-q)^2 < b*q^2 := by
    have u : (q : ℝ)^2 + 1 ≤ b := by exact_mod_cast lo
    have v : (b : ℝ) ≤ (q : ℝ)^2 + 2*q := by exact_mod_cast hi
    have nonneg := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr
      (show (b : ℝ) ≤ (q : ℝ)^2 + 2*q+1 by linarith only [v]))
    have m := mul_le_mul_of_nonneg_right v (sq_nonneg (q : ℝ))
    have ans : ((b-1-q : ℕ) : ℝ)^2 < (b : ℝ)*(q : ℝ)^2 := by
      rw [Nat.cast_sub (by omega : q ≤ b-1),Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
      linarith only [m,nonneg,pow_pos (by exact_mod_cast pos : 0 < (q : ℝ)) 2]
    exact_mod_cast ans
  rw [Nat.mul_add] at le
  have first : q*t ≤ (b-1-q)*(b-2) := by
    rw [Nat.sub_mul]
    omega
  have step := lt_of_le_of_lt (Nat.pow_le_pow_left first 2)
    (show ((b-1-q)*(b-2))^2 < b*q^2*(b-2)^2 by
      rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right a (pow_pos (by omega) _))
  rw [mul_pow,show b*q^2*(b-2)^2 = q^2*(b*(b-2)^2) by ring] at step
  exact Nat.lt_of_mul_lt_mul_left step

theorem equality_parameters (h : IsFamily v) (nc : ∃ i, IsNonclassical (v i))
    (eq : t^2 = (n-t)*(n-t-2)^2) :
    ∃ q : ℕ, 2 ≤ q ∧ n-t = q^2 ∧ t = q*(q^2-2) ∧ n = t+q^2 := by
  obtain ⟨i,hi⟩ := nc
  have gap := (upper i.pos h ⟨i,hi⟩).1
  let b := n-t
  let q := b.sqrt
  obtain ⟨low,high⟩ := sqrt_interval b
  change q^2 ≤ b at low
  change b ≤ q^2+2*q at high
  have bg : 2 < b := by unfold b; omega
  have big : t ≤ q*(b-2) := by
    by_contra! over
    have pos := enough gap eq.le over
    have strict : q^2 < b := by
      by_contra! hn
      have step := Nat.pow_lt_pow_left over (by decide : 2 ≠ 0)
      rw [mul_pow,eq] at step
      exact step.not_ge (Nat.mul_le_mul_right _ hn)
    have sec := (rounding_nat h ⟨i,hi⟩).resolve_left over.not_ge
    rw [show n-2 = t+(b-2) by unfold b; omega] at sec
    exact eq.not_lt (second_strict (by omega : 0 < q) bg high strict sec)
  have bq : b = q^2 := by
    have a := Nat.pow_le_pow_left big 2
    rw [mul_pow,eq] at a
    exact le_antisymm (Nat.le_of_mul_le_mul_right a (pow_pos (by omega : 0 < b-2) _)) low
  have t_eq : t = q*(q^2-2) := by
    change t^2 = b*(b-2)^2 at eq
    rw [bq,← mul_pow] at eq
    simpa only [sq,Nat.mul_self_inj] using eq
  refine ⟨q,?_,bq,t_eq,?_⟩
  · by_contra! hn
    have := Nat.pow_le_pow_left (show q ≤ 1 by omega) 2
    omega
  · unfold b at *
    omega

end Strict
end Nonclassical
