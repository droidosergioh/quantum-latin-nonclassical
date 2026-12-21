module

public import Nonclassical.IncidenceSize
public import Nonclassical.LineSupport

/-! # Sums on lines, common neighbours and completions with constant overlaps -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n t q : ℕ} {A : Table d n} {s : Square n} {x y z : Cell n} {l : Line d n}

lemma far_symm : y ∈ far A x ↔ x ∈ far A y :=
  mem_far.trans ((forall_congr' fun _ => ne_comm).trans mem_far.symm)

lemma far_ne (hd : 0 < d) (hy : y ∈ far A x) : x ≠ y :=
  fun eq => mem_far.mp hy ⟨0,hd⟩ (congrArg _ eq.symm)

lemma far_or_collinear (ne : x ≠ y) : y ∈ far A x ∨ Collinear A x y := by
  by_cases a : y ∈ far A x
  · exact Or.inl a
  rw [mem_far] at a
  push Not at a
  obtain ⟨j,hj⟩ := a
  exact Or.inr ⟨ne,j,hj.symm⟩

lemma through_not_far (hx : x ∈ line A l) (hy : y ∈ line A l) : y ∉ far A x :=
  fun e => mem_far.mp e l.1 ((mem_line.mp hy).trans (mem_line.mp hx).symm)

lemma B_symm (A : Table d n) (x y : Cell n) : B A x y = B A y x := inter_comm _ _

lemma sum_parallel {R : Type*} [AddCommMonoid R] (A : Table d n) (j : Fin d)
    (f : Cell n → R) :
    ∑ c, ∑ z ∈ line A (j,c), f z = ∑ z, f z := by
  simp only [line,sum_filter]
  rw [sum_comm]
  simp

lemma count_parallel (A : Table d n) (j : Fin d) (S : Finset (Cell n)) :
    ∑ c, (S ∩ line A (j,c)).card = S.card := by
  have e := sum_parallel A j (fun z => if z ∈ S then 1 else 0)
  simpa only [sum_boole,filter_mem_eq_inter,inter_comm _ S,inter_univ,Nat.cast_id] using e

lemma IsOA.adj_count (oa : IsOA A) (hd : 2 ≤ d) (hy : y ∈ far A x) :
    (B A x y).card + 1 + d*(n-d) = (n-1)*(n+1-d) := by
  have xy : y ∉ far A y := fun e => far_ne (by omega) e rfl
  have e := oa.split_at ((far A x).erase y) (notMem_erase y _)
  have size (j : Fin d) :
      ((far A x).erase y ∩ line A (j,A j y)).card = n-d := by
    have miss : x ∉ line A (j,A j y) := fun h =>
      mem_far.mp (far_symm.mp hy) j (mem_through.mp h)
    rw [erase_inter,card_erase_of_mem (mem_inter.mpr ⟨hy,mem_through.mpr rfl⟩),
      oa.far_on_line hd _ miss]
    omega
  rw [sum_congr rfl (fun j _ => size j),sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    erase_inter,erase_eq_of_notMem (fun hz => xy (mem_inter.mp hz).2),
    card_erase_of_mem hy] at e
  have pos := card_pos.mpr ⟨y,hy⟩
  rw [← oa.far_card hd x]
  unfold B
  omega

lemma IsOA.adj_size {A : Table (t+1) n} (oa : IsOA A) (ht : 0 < t)
    (gap : t+2 ≤ n) (hy : y ∈ far A x) :
    (B A x y).card = (n-2) + (n-t-1)*(n-t-2) := by
  have e := oa.adj_count (by omega) hy
  rw [show n+1-(t+1) = n-t by omega,show n-(t+1)=n-t-1 by omega] at e
  rw [show n-t-1 = (n-t-2)+1 by omega,show n-t = (n-t-2)+2 by omega,
    show n-1 = (n-t-2)+1+t by omega,Nat.add_sub_cancel] at e
  rw [show n-2 = (n-t-2)+t by omega,show n-t-1 = (n-t-2)+1 by omega]
  linarith only [e]

namespace Completion
variable (h : Completion A s)
include h

lemma hit_far (ne : x ≠ y) (hit : inner ℂ (s x) (s y) ≠ 0) : y ∈ far A x :=
  h.far_of_hit ne (mass_ne.mpr hit)

lemma full_sum (j : Fin d) (x y : Cell n) :
    ∑ z, crossTerm s x y z = (n : ℂ) * inner ℂ (s x) (s y) := by
  rw [← sum_parallel A j]
  simp only [h.sum_cross_line,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma adj_sum (hd : 0 < d) (hy : y ∈ far A x) :
    ∑ z ∈ B A x y, crossTerm s x y z = ((n : ℂ) - 2) * inner ℂ (s x) (s y) := by
  have ne := far_ne hd hy
  have absent (a : Cell n) : a ∉ far A a := fun e => far_ne hd e rfl
  have sx : x ∉ B A x y := fun hz => absent x (mem_B.mp hz).1
  have sy : y ∉ B A x y := fun hz => absent y (mem_B.mp hz).2
  have e : ∑ z ∈ insert x (insert y (B A x y)), crossTerm s x y z =
      ∑ z, crossTerm s x y z := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    simp only [mem_insert,not_or] at hz
    by_contra hn
    obtain ⟨u,w⟩ := crossTerm_ne.mp hn
    exact hz.2.2 (mem_B.mpr ⟨h.far_of_hit (Ne.symm hz.1) u,
      h.far_of_hit (Ne.symm hz.2.1) w⟩)
  have ex : crossTerm s x y x = inner ℂ (s x) (s y) := by simp [crossTerm,h.unit]
  have ey : crossTerm s x y y = inner ℂ (s x) (s y) := by simp [crossTerm,h.unit]
  rw [sum_insert (by simp [ne,sx]),sum_insert sy,ex,ey,h.full_sum ⟨0,hd⟩] at e
  linear_combination e

end Completion

/-- All available positions have the specified nonzero modulus. -/
structure Flat (A : Table d n) (s : Square n) (q : ℕ) : Prop where
  oa : IsOA A
  comp : Completion A s
  two : 2 ≤ d
  value : ∀ {x y}, y ∈ far A x → (q : ℝ) * overlap s x y = 1

namespace Flat
variable (h : Flat A s q)
include h

lemma hit (hy : y ∈ far A x) : inner ℂ (s x) (s y) ≠ 0 := by
  intro zero
  have e := h.value hy
  simp [overlap,zero] at e

lemma mass_val (hy : y ∈ far A x) : (q : ℝ)^2 * mass s x y = 1 := by
  rw [mass,← mul_pow,h.value hy,one_pow]

lemma both (hz : z ∈ B A x y) : crossTerm s x y z ≠ 0 :=
  crossTerm_ne.mpr ⟨mass_ne.mpr (h.hit (mem_B.mp hz).1),mass_ne.mpr (h.hit (mem_B.mp hz).2)⟩

lemma components_eq (miss : x ∉ line A l) : components A s x l = far A x ∩ line A l := by
  ext z
  rw [mem_components,mem_inter,mass_symm]
  constructor
  · rintro ⟨hz,hit⟩
    exact ⟨h.comp.far_of_hit (fun e => miss (e.symm ▸ hz)) hit,hz⟩
  · rintro ⟨hit,hz⟩
    exact ⟨hz,mass_ne.mpr (h.hit hit)⟩

lemma norm_cross (hz : z ∈ B A x y) : (q : ℝ)^2 * ‖crossTerm s x y z‖ = 1 := by
  rw [crossTerm,norm_mul,show ‖inner ℂ (s z) (s y)‖ = overlap s y z from overlap_symm _ _ _]
  change (q : ℝ)^2 * (overlap s x z * overlap s y z) = 1
  rw [sq,mul_mul_mul_comm,h.value (mem_B.mp hz).1,h.value (mem_B.mp hz).2,one_mul]

end Flat
end Nonclassical.Incidence
