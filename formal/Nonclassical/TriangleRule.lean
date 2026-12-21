module

public import Nonclassical.TightArray
import Mathlib.Analysis.Convex.TriangleEquality
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # Equality in resolution of the inner product -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n t q : ℕ} {A : Table d n} {s : Square n} {x y z : Cell n} {l : Line d n}

lemma same_terms {ι : Type} {S : Finset ι} {f : ι → ℂ} {a : ℂ}
    (eq : ∑ i ∈ S, f i = (S.card : ℂ)*a) (val : ∀ i ∈ S, ‖f i‖ = ‖a‖) :
    ∀ i ∈ S, f i = a := by
  have tight : ‖∑ i ∈ S, f i‖ = ∑ i ∈ S, ‖f i‖ := by
    rw [eq,norm_mul,Complex.norm_natCast,sum_congr rfl val,sum_const,nsmul_eq_mul]
  obtain ⟨c,hc⟩ := norm_sum_eq_iff_exists_smul.mp tight
  intro i hi
  have all (j) (hj : j ∈ S) : f j = f i := by
    rw [hc _ hj,hc _ hi,val _ hi,val _ hj]
  rw [sum_congr rfl all,sum_const,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (by exact_mod_cast (card_pos.mpr ⟨i,hi⟩).ne') eq

namespace Flat
variable (h : Flat A s q)
include h

lemma scale_norm (hz : z ∈ B A x y) (hy : y ∈ far A x) :
    ‖(q : ℂ)*crossTerm s x y z‖ = ‖inner ℂ (s x) (s y)‖ := by
  have qp : (q : ℝ) ≠ 0 := left_ne_zero_of_mul ((h.value hy).trans_ne one_ne_zero)
  rw [norm_mul,Complex.norm_natCast]
  apply mul_left_cancel₀ qp
  rw [← mul_assoc,← sq,h.norm_cross hz]
  exact (h.value hy).symm

lemma on_line (hx : x ∉ line A l) (hy : y ∉ line A l) :
    ∑ z ∈ B A x y ∩ line A l, crossTerm s x y z = inner ℂ (s x) (s y) := by
  rw [← h.comp.sum_cross_line x y l]
  apply sum_subset inter_subset_right
  intro z hz hnot
  by_contra hn
  obtain ⟨a,b⟩ := crossTerm_ne.mp hn
  exact hnot (mem_inter.mpr ⟨mem_B.mpr ⟨h.comp.far_of_hit (fun e => hx (e.symm ▸ hz)) a,
    h.comp.far_of_hit (fun e => hy (e.symm ▸ hz)) b⟩,hz⟩)

theorem terms_min (adj : y ∈ far A x) (hx : x ∉ line A l) (hy : y ∉ line A l) :
    q ≤ (B A x y ∩ line A l).card := by
  have p := norm_pos_iff.mpr (h.hit adj)
  have e := norm_sum_le (B A x y ∩ line A l) (fun z => (q : ℂ)*crossTerm s x y z)
  rw [← mul_sum,h.on_line hx hy,norm_mul,Complex.norm_natCast,
    sum_congr rfl (fun z hz => h.scale_norm (mem_inter.mp hz).1 adj),sum_const,nsmul_eq_mul] at e
  exact_mod_cast le_of_mul_le_mul_right e p

lemma phase_on_line (adj : y ∈ far A x) (hx : x ∉ line A l) (hy : y ∉ line A l)
    (few : (B A x y ∩ line A l).card = q) (hz : z ∈ B A x y ∩ line A l) :
    (q : ℂ)*crossTerm s x y z = inner ℂ (s x) (s y) := by
  apply same_terms (S := B A x y ∩ line A l) (f := fun w => (q : ℂ)*crossTerm s x y w)
    _ (fun w hw => h.scale_norm (mem_inter.mp hw).1 adj) _ hz
  rw [← mul_sum,h.on_line hx hy,few]

lemma mass_product (hy : y ∈ far A x) :
    (q : ℂ)^2 * (inner ℂ (s x) (s y) * inner ℂ (s y) (s x)) = 1 := by
  rw [← complex_mass,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,
    h.mass_val hy,Complex.ofReal_one]

lemma ortho (ne : x ≠ y) (notfar : y ∉ far A x) : inner ℂ (s x) (s y) = 0 :=
  h.comp.orthogonal ((far_or_collinear ne).resolve_left notfar)

end Flat

namespace Tight
variable {A : Table (t+1) n} (h : Tight A s q)
include h

/-- The triangle rule is phase invariant. No rephasing of any entry is needed. -/
theorem triangle (hy : y ∈ far A x) (hz : z ∈ B A x y) :
    (q : ℂ)*crossTerm s x y z = inner ℂ (s x) (s y) := by
  have gap := h.gap
  apply same_terms (S := B A x y) (f := fun w => (q : ℂ)*crossTerm s x y w)
    _ (fun w hw => h.toFlat.scale_norm hw hy) _ hz
  rw [← mul_sum,h.comp.adj_sum (Nat.succ_pos _) hy,h.adjacent_size hy,
    Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num
  ring

theorem terms_exact (adj : y ∈ far A x) {l : Line (t+1) n}
    (hx : x ∉ line A l) (hy : y ∉ line A l) :
    (B A x y ∩ line A l).card = q := by
  have e := sum_congr (s₁ := B A x y ∩ line A l) rfl
    (fun z hz => h.triangle adj (mem_inter.mp hz).1)
  rw [← mul_sum,h.toFlat.on_line hx hy,sum_const,nsmul_eq_mul] at e
  exact_mod_cast (mul_right_cancel₀ (h.toFlat.hit adj) e.symm)

end Tight
end Nonclassical.Incidence
