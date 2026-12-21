module

public import Nonclassical.EightBlocks
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The bound of fourteen by sign vectors, independently of any completion -/

@[expose] public section
noncomputable section

namespace Nonclassical.Signs
open Finset
variable {α : Type} [DecidableEq α] {D U V : Finset α} {S : Finset (Finset α)}

def sign (U : Finset α) (a : α) : ℝ := if a ∈ U then 1 else -1

lemma dot (u : U ⊆ D) (v : V ⊆ D) :
    ∑ a ∈ D, sign U a * sign V a =
      4*((U ∩ V).card : ℝ) - 2*U.card - 2*V.card + D.card := by
  have item (a : α) : sign U a * sign V a =
      4 * (if a ∈ U ∩ V then (1 : ℝ) else 0) -
        2 * (if a ∈ U then 1 else 0) - 2 * (if a ∈ V then 1 else 0) + 1 := by
    by_cases au : a ∈ U <;> by_cases av : a ∈ V <;> norm_num [sign,au,av]
  simp only [item,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,
    mul_one,filter_mem_eq_inter,inter_eq_right.mpr u,inter_eq_right.mpr v,
    inter_eq_right.mpr (inter_subset_left.trans u : U ∩ V ⊆ D)]

/-- Append the all-minus-one vector to the given orthogonal sign vectors. -/
theorem seven (size : D.card = 8) (sub : ∀ U ∈ S, U ⊆ D)
    (four : ∀ U ∈ S, U.card = 4)
    (meet : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → (U ∩ V).card = 2) : S.card ≤ 7 := by
  let f : Option ↥S → Finset α := fun i => i.elim ∅ Subtype.val
  let M : Matrix (Option ↥S) ↥D ℝ := Matrix.of (fun i a => sign (f i) a.val)
  have inside (i) : f i ⊆ D := by
    cases i with
    | none => exact empty_subset _
    | some i => exact sub _ i.property
  have gram : M * M.transpose = (8 : ℝ) • 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    change (∑ a : ↥D, sign (f i) a.val * sign (f j) a.val) = _
    rw [← sum_subtype D (p := fun a => a ∈ D) (fun _ => Iff.rfl)
      (fun a => sign (f i) a * sign (f j) a),dot (inside i) (inside j),size]
    cases i with
    | none =>
      cases j with
      | none => norm_num [f]
      | some j => norm_num [f,four _ j.property]
    | some i =>
      cases j with
      | none => norm_num [f,four _ i.property]
      | some j =>
        by_cases ij : i = j
        · subst j
          norm_num [f,four _ i.property]
        · have e := meet _ i.property _ j.property (fun e => ij (Subtype.ext e))
          norm_num [f,e,four _ i.property,four _ j.property,ij]
  have det : (M * M.transpose).det ≠ 0 := by
    rw [gram,Matrix.det_smul,Matrix.det_one,mul_one]
    positivity
  have total := (Matrix.rank_mul_le_left M M.transpose).trans (Matrix.rank_le_card_width M)
  rw [Matrix.rank_of_det_ne_zero det,Fintype.card_option,Fintype.card_coe,Fintype.card_coe,
    size] at total
  omega

lemma two (hu : U.card = 4) (hv : V.card = 4) (ne : U ≠ V)
    (pos : 0 < (U ∩ V).card) (even : Even (U ∩ V).card) : (U ∩ V).card = 2 := by
  have lt : (U ∩ V).card < 4 := by
    by_contra! no
    exact ne ((eq_of_subset_of_card_le inter_subset_left (hu.trans_le no)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hv.trans_le no)))
  rw [Nat.even_iff] at even
  omega

/-- Split by membership of one fixed letter. Each side contains at most one
of each complementary pair and hence at most seven sign vectors. -/
theorem fourteen (size : D.card = 8) (sub : ∀ U ∈ S, U ⊆ D)
    (four : ∀ U ∈ S, U.card = 4)
    (even : ∀ U ∈ S, ∀ V ∈ S, Even (U ∩ V).card) : S.card ≤ 14 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  have bound (T : Finset (Finset α)) (inside : T ⊆ S)
      (fixed : ∀ U ∈ T, ∀ V ∈ T, a ∈ U ↔ a ∈ V) : T.card ≤ 7 := by
    refine seven size (fun U h => sub _ (inside h)) (fun U h => four _ (inside h)) ?_
    intro U u V v ne
    have hu := four U (inside u)
    have hv := four V (inside v)
    apply two hu hv ne _ (even _ (inside u) _ (inside v))
    by_cases au : a ∈ U
    · exact card_pos.mpr ⟨a,mem_inter.mpr ⟨au,(fixed _ u _ v).mp au⟩⟩
    have no : a ∉ U ∪ V := fun e => (mem_union.mp e).elim au (fun av => au ((fixed _ u _ v).mpr av))
    have low : (U ∪ V).card < D.card := card_lt_card
      ⟨union_subset (sub _ (inside u)) (sub _ (inside v)),fun h => no (h ha)⟩
    have := card_union_add_card_inter U V
    omega
  have first := bound (S.filter fun U => a ∈ U) (filter_subset _ _)
    (fun _ u _ v => iff_of_true (mem_filter.mp u).2 (mem_filter.mp v).2)
  have second := bound (S.filter fun U => a ∉ U) (filter_subset _ _)
    (fun _ u _ v => iff_of_false (mem_filter.mp u).2 (mem_filter.mp v).2)
  have eq := card_filter_add_card_filter_not (s := S) (fun U => a ∈ U)
  omega

end Nonclassical.Signs

namespace Nonclassical.Incidence.Four

open Finset
variable {A : Table 5 8} {s : Square 8}

/-- Apply the general sign bound directly to the external supports. -/
theorem sign_bound (h : Tight A s 2) (l : Line 5 8) :
    ((univ \ line A l).image (fun x => components A s x l)).card ≤ 14 := by
  refine Signs.fourteen (h.oa.line_card h.two l) ?_ ?_ ?_
  · intro U u
    obtain ⟨x,_,rfl⟩ := mem_image.mp u
    exact fun _ a => (mem_components.mp a).1
  · intro U u
    obtain ⟨x,off,rfl⟩ := mem_image.mp u
    have miss := (mem_sdiff.mp off).2
    rw [h.toFlat.components_eq miss,size h miss]
  · intro U u V v
    obtain ⟨x,m,rfl⟩ := mem_image.mp u
    obtain ⟨y,n,rfl⟩ := mem_image.mp v
    have hx := (mem_sdiff.mp m).2
    have hy := (mem_sdiff.mp n).2
    rw [h.toFlat.components_eq hx,h.toFlat.components_eq hy,← as_inter]
    exact even h hx hy

end Nonclassical.Incidence.Four
