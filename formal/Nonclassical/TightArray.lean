module

public import Nonclassical.Rounding
public import Nonclassical.ParallelLines

/-! # Structure forced by equality at a square -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset Incidence
variable {n t q : ℕ} {v : Family t n} {i : Fin t} {s : Square n} {A : Table (t+1) n}

namespace Strict

/-- At the equality parameters, every cell of the selected output is a singleton. -/
theorem all_single (h : IsFamily v) (nc : IsNonclassical (v i))
    (eq : t^2 = (n-t)*(n-t-2)^2) (x : Cell n) : mult (v i) x = 1 := by
  have gap := (upper i.pos h ⟨i,nc⟩).1
  have width : RowBound (v i) (n-t) := by
    intro y r miss
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < n-t-2 by omega) 2)
    rw [← eq]
    exact (missing_bound i.pos h i y r miss).2
  have large : 0 < (n : ℝ) - t - 1 := by
    have e : (t : ℝ) + 2 < n := by exact_mod_cast gap
    linarith only [e]
  have alt (y : Cell n) : mult (v i) y = 1 ∨ mult (v i) y = n := by
    by_cases full : mult (v i) y = n
    · exact Or.inr full
    have p := h.partial_bound i y width (lt_of_le_of_ne ((h.square i).mult_le y) full)
    rw [Nat.cast_sub (by omega : t ≤ n),denominator,mul_comm ((n : ℝ)-1)] at p
    have le := le_of_mul_le_mul_left p large
    have ml : (mult (v i) y : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by exact_mod_cast i.pos)
      linarith only [le]
    exact Or.inl (le_antisymm (by exact_mod_cast ml) (mult_pos _ _))
  have cost := h.full_bound i alt nc width
  rw [Nat.cast_sub (by omega : t ≤ n)] at cost
  apply (alt x).resolve_right
  intro full
  have pos : 0 < (fullRays (v i)).card :=
    card_pos.mpr ⟨_,mem_fullRays.mpr ⟨x,full,rfl⟩⟩
  have p := mul_pos (show 0 < ((fullRays (v i)).card : ℝ) by exact_mod_cast pos) large
  linarith only [cost,p]

theorem companions (h : IsFamily v) (nc : IsNonclassical (v i))
    (eq : t^2 = (n-t)*(n-t-2)^2) (j : Fin t) (ne : j ≠ i) : IsClassical (v j) := by
  apply (classical_iff (h.square j)).mpr
  intro ncj
  have step := (p_two h ⟨j,i,ne,ncj,nc⟩).2
  rw [eq,← Nat.mul_assoc] at step
  have gap := (upper i.pos h ⟨i,nc⟩).1
  have le := Nat.le_of_mul_le_mul_right step (pow_pos (by omega : 0 < n-t-2) _)
  omega

lemma sum_far (hs : IsSquare s) (h : Completion A s) (x : Cell n) :
    (∑ z ∈ far A x, mass s x z) + 1 = n := by
  have no : x ∉ far A x := fun hy => far_ne (Nat.succ_pos _) hy rfl
  have e : ∑ z ∈ insert x (far A x), mass s x z = ∑ z, mass s x z := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    by_contra hn
    exact hz (mem_insert.mpr (.inr (h.far_of_hit (fun eq =>
      hz (mem_insert.mpr (.inl eq.symm))) hn)))
  rw [sum_insert no,mass,hs.overlap_self,one_pow,hs.total_mass,add_comm] at e
  exact e

lemma of_cap (hs : IsSquare s) (h : Completion A s) (oa : IsOA A) (ht : 0 < t)
    (size : n = t+q^2)
    (cap : ∀ x y, y ∈ far A x → (q : ℝ)*overlap s x y ≤ 1) : Flat A s q := by
  refine ⟨oa,h,by omega,?_⟩
  intro x y hy
  have lower (z) (hz : z ∈ far A x) : (q : ℝ)^2 * mass s x z ≤ 1 := by
    rw [mass,← mul_pow]
    simpa only [one_pow] using (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _)
      (overlap_nonneg _ _ _)) zero_le_one).mpr (cap x z hz)
  have e : ∑ z ∈ far A x, (q : ℝ)^2 * mass s x z = ∑ _z ∈ far A x, (1 : ℝ) := by
    rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one,oa.far_card (by omega),
      show n+1-(t+1) = q^2 by omega,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    rw [eq_sub_of_add_eq (sum_far hs h x)]
    ring
  have eq := (sum_eq_sum_iff_of_le lower).mp e y hy
  rw [mass,← mul_pow] at eq
  exact (sq_eq_sq₀ (mul_nonneg (Nat.cast_nonneg _) (overlap_nonneg _ _ _))
    zero_le_one).mp (by rwa [one_pow])

end Strict

namespace Incidence

/-- The order and all overlap equalities of the extremal case. -/
structure Tight (A : Table (t+1) n) (s : Square n) (q : ℕ) : Prop extends Flat A s q where
  large : 2 ≤ q
  size : n = t + q^2
  parameter : t + 2*q = q^3

namespace Tight
variable (h : Tight A s q)
include h

lemma tpos : 0 < t := by have := h.two; omega
lemma pos : 0 < q := by have := h.large; omega
lemma gap : t+2 < n := by
  have := Nat.pow_le_pow_left h.large 2
  have := h.size
  omega

lemma real_n : (n : ℝ) = t + (q : ℝ)^2 := by exact_mod_cast h.size
lemma real_t : (t : ℝ) = (q : ℝ)^3 - 2*q := by
  apply eq_sub_of_add_eq
  exact_mod_cast h.parameter
lemma complex_n : (n : ℂ) = t + (q : ℂ)^2 := by exact_mod_cast h.size
lemma complex_t : (t : ℂ) = (q : ℂ)^3 - 2*q := by
  apply eq_sub_of_add_eq
  exact_mod_cast h.parameter

lemma far_size (x : Cell n) : (far A x).card = (n-1)*q^2 := by
  rw [h.oa.far_card h.two,show n+1-(t+1)=q^2 by have := h.size; omega]

lemma adjacent_size {x y : Cell n} (hy : y ∈ far A x) :
    (B A x y).card = q*(n-2) := by
  rw [h.oa.adj_size h.tpos h.gap.le hy]
  have gap := h.gap
  suffices (((n-2 : ℕ) : ℝ) + ((n-t-1 : ℕ) : ℝ)*((n-t-2 : ℕ) : ℝ)) =
      (q : ℝ)*((n-2 : ℕ) : ℝ) by exact_mod_cast this
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 1 ≤ n-t),
    Nat.cast_sub (by omega : 2 ≤ n-t),Nat.cast_sub (by omega : t ≤ n),h.real_n,h.real_t]
  norm_num
  ring

lemma orthogonal_size {x y : Cell n} (col : Collinear A x y) :
    (B A x y).card = (q^2-1)*q^2 := by
  have gap := h.gap
  have size := h.size
  rw [h.oa.sizeB h.two col,show n-(t+1)+1 = q^2 by omega,
    show n-(t+1) = q^2-1 by omega]

end Tight
end Incidence

theorem tight_of_equality (h : IsFamily v) (nc : IsNonclassical (v i))
    (eq : t^2 = (n-t)*(n-t-2)^2) :
    ∃ (q : ℕ) (A : Table (t+1) n), Tight A (v i) q := by
  obtain ⟨q,lo,_,te,size⟩ := Strict.equality_parameters h ⟨i,nc⟩ eq
  obtain ⟨A,oa,c⟩ := h.array_of_others (Strict.companions h nc eq)
  have gap := (upper i.pos h ⟨i,nc⟩).1
  have param : t + 2*q = q^3 := by
    rw [te,Nat.mul_sub,show q*q^2 = q^3 by ring,Nat.mul_comm 2 q]
    exact Nat.sub_add_cancel (by rw [show q^3 = q*q^2 by ring]
                                 exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨q,A,Strict.of_cap (h.square i) c oa i.pos size ?_,lo,size,param⟩
  intro x y hy
  have diff := Strict.single_diff (Strict.all_single h nc eq x) (far_ne (Nat.succ_pos _) hy)
  by_cases hit : inner ℂ (v i x) (v i y) = 0
  · simp [overlap,hit]
  have e := angle_mul h i x y diff hit
  have p : 0 < (q : ℝ)^2 - 2 :=
    sub_pos.mpr (by exact_mod_cast (show 2 < q^2 by omega))
  have tr : (t : ℝ) = (q : ℝ)*((q : ℝ)^2-2) := by
    rw [te,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ q^2),Nat.cast_pow]
    norm_num
  rw [show (n : ℝ) = t + (q : ℝ)^2 by exact_mod_cast size,tr] at e
  apply le_of_mul_le_mul_right _ p
  linarith only [e]

end Nonclassical
