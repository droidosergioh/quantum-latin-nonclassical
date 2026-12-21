module

public import Nonclassical.SharedCounts

/-! # The multiplicity and row estimates above the first rounding threshold -/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i : Fin t} {x y : Cell n} {s : Square n}

namespace Strict

lemma needed_occ (hs : IsSquare s) (eq : ray (s x) = ray (s y)) {w : ℕ}
    (rows : RowBound s w) :
    w * (n - mult s x) + mult s x ≤ (shared s x y).card := by
  have dis : Disjoint (needed s x) (occ s x) := by
    apply disjoint_left.mpr
    intro z hz hzo
    exact mem_missingRows.mp (mem_needed.mp hz).1 z.2 (mem_occ.mp hzo)
  have sub : needed s x ∪ occ s x ⊆ shared s x y := by
    intro z hz
    rw [mem_shared,← hs.mass_congr eq,and_self]
    rcases mem_union.mp hz with h | h
    · exact (mem_needed.mp h).2
    · exact mass_ne.mpr (hs.inner_ne_of_ray_eq (mem_occ.mp h))
  have e := card_le_card sub
  rw [card_union_of_disjoint dis] at e
  exact le_trans (Nat.add_le_add_right (needed_lower hs rows x) _) e

lemma few (u q m : ℕ) (size : n = t + u + 2) (lo : 2 ≤ q)
    (hi : u + 2 ≤ q^2 + 2*q) (big : q*u < t) (half : 2*m+3 ≤ n)
    (le : (q^2+1)*(n-m) + m ≤ n + (u+1)*u) : False := by
  rw [Nat.add_mul,one_mul] at le
  have low : (q*u + u + 5)*q^2 < 2*((u+1)*u) := by
    calc
      _ < (2*(n-m))*q^2 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 * (q^2 * (n-m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (by omega)
  by_cases eq : q = 2
  · subst q
    norm_num at hi low
    have e := Nat.mul_le_mul_right u (show u+1 ≤ 7 by omega)
    omega
  · have a : u+1 ≤ 2*q^2 := by nlinarith
    have b : 4*u ≤ q*u+u+5 := by
      have := Nat.mul_le_mul_right u (show 3 ≤ q by omega)
      omega
    apply low.not_ge
    calc
      _ ≤ 2*(2*q^2*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)
      _ = 4*u*q^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b

lemma row_width (h : IsFamily v) (i : Fin t) {q : ℕ} (big : q*(n-t-2) < t) :
    RowBound (v i) (q^2+1) := by
  intro x r miss
  have e := (missing_bound i.pos h i x r miss).2
  by_contra! no
  have f := Nat.mul_le_mul_right ((n-t-2)^2) (show (support (v i) x r).card ≤ q^2 by omega)
  rw [← mul_pow] at f
  exact (not_le_of_gt (Nat.pow_lt_pow_left big (by decide : 2 ≠ 0))) (e.trans f)

theorem one_or_full (h : IsFamily v) (i : Fin t) (gap : t + 2 < n) {q : ℕ}
    (lo : 2 ≤ q) (hi : n-t ≤ q^2+2*q) (big : q*(n-t-2) < t) (x : Cell n) :
    mult (v i) x = 1 ∨ mult (v i) x = n := by
  by_cases full : mult (v i) x = n
  · exact Or.inr full
  left
  by_contra no
  have multLe := (h.square i).mult_le x
  have multPos := mult_pos (v i) x
  have many : 1 < (occ (v i) x).card := by change 1 < mult (v i) x; omega
  obtain ⟨y,hy,ne⟩ := exists_mem_ne many x
  have eq := mem_occ.mp hy
  have small : n < 2 * (t + 1) := by
    have := Nat.mul_le_mul_right (n-t-2) lo
    omega
  have half := (h.partial_half small i x (by omega)).2
  have count := (needed_occ (h.square i) eq (row_width h i big)).trans
    (h.shared_bound gap.le ne.symm ((h.square i).inner_ne_of_ray_eq eq))
  rw [show n-t-1 = n-t-2+1 by omega] at count
  exact few (n-t-2) q _ (by omega) lo (by omega) big half count

lemma single (hs : IsSquare s) (alt : ∀ z, mult s z = 1 ∨ mult s z = n)
    (ne : ray (s x) ≠ ray (s y)) (hit : inner ℂ (s x) (s y) ≠ 0) : mult s y = 1 :=
  (alt y).resolve_right (fun eq => hit (hs.full_orthogonal ne eq))

lemma single_diff (one : mult s x = 1) (ne : x ≠ y) : ray (s x) ≠ ray (s y) := by
  intro eq
  have e := mem_occ.mpr eq
  rw [occ_singleton one,mem_singleton] at e
  exact ne e.symm

def onRow (s : Square n) (x y : Cell n) (r : Fin n) : Finset (Fin n) :=
  support s x r ∩ support s y r

lemma mem_onRow {r c : Fin n} :
    c ∈ onRow s x y r ↔ crossTerm s x y (r,c) ≠ 0 := by
  rw [onRow,mem_inter,mem_support,mem_support,crossTerm_ne,mass_ne,mass_ne]

lemma row_sum (hs : IsSquare s) (x y : Cell n) (r : Fin n) :
    ∑ c ∈ onRow s x y r, crossTerm s x y (r,c) = inner ℂ (s x) (s y) := by
  obtain ⟨B,hB⟩ := hs.row r
  have e := B.sum_inner_mul_inner (s x) (s y)
  rw [hB] at e
  apply Eq.trans _ e
  exact sum_subset (subset_univ _) fun _ _ hc => not_ne_iff.mp (mt mem_onRow.mpr hc)

lemma row_pos (hs : IsSquare s) (hit : inner ℂ (s x) (s y) ≠ 0) (r : Fin n) :
    0 < (onRow s x y r).card := by
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero ((row_sum hs x y r).trans_ne hit)
  exact card_pos.mpr ⟨a,ha⟩

lemma count_rows (s : Square n) (x y : Cell n) :
    ∑ r, (onRow s x y r).card = (shared s x y).card := by
  classical
  rw [shared,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [← mem_onRow,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

lemma norm_cross (s : Square n) (x y z : Cell n) :
    ‖crossTerm s x y z‖ = overlap s x z * overlap s y z := by
  rw [crossTerm,norm_mul,overlap_symm s y z]
  rfl

lemma row_many (hs : IsSquare s) {q : ℕ} (small : q * overlap s x y < 1)
    (hit : inner ℂ (s x) (s y) ≠ 0) {r : Fin n}
    (bound : ∀ c ∈ onRow s x y r, ‖crossTerm s x y (r,c)‖ ≤ overlap s x y ^ 2) :
    q < (onRow s x y r).card := by
  have pos : 0 < overlap s x y := norm_pos_iff.mpr hit
  by_contra! le
  have bad : overlap s x y < overlap s x y :=
    calc
      _ = ‖∑ c ∈ onRow s x y r, crossTerm s x y (r,c)‖ := by rw [row_sum hs]; rfl
      _ ≤ ∑ c ∈ onRow s x y r, ‖crossTerm s x y (r,c)‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ onRow s x y r, overlap s x y ^ 2 := sum_le_sum bound
      _ = (onRow s x y r).card * overlap s x y ^ 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q * overlap s x y ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast le) (sq_nonneg _)
      _ < _ := by linarith only [mul_lt_mul_of_pos_right small pos]
  exact (lt_irrefl _ bad)

end Strict
end Nonclassical
