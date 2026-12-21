module

public import Nonclassical.TriangleRule

/-! # The eleven common neighbours at order seven -/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Incidence
variable {A : Table 4 7} {s : Square 7} {x y : Cell 7}

/-- Eleven objects distributed across five classes of size at least two. -/
lemma eleven {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (size : S.card = 5) (many : ∀ a ∈ S, 2 ≤ f a) (total : ∑ a ∈ S, f a = 11) :
    ∃ a ∈ S, f a = 3 ∧ ∀ b ∈ S, b ≠ a → f b = 2 := by
  let e (a) := f a - 2
  have split : ∑ a ∈ S, (e a + 2) = 11 := by
    rw [sum_congr rfl (fun a ha => Nat.sub_add_cancel (many a ha)),total]
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size] at split
  have unit : ∑ a ∈ S, e a = 1 := by omega
  obtain ⟨a,ha,ne⟩ := exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  rw [← sum_erase_add _ _ ha] at unit
  have one : e a = 1 := by omega
  have zero : ∑ b ∈ S.erase a, e b = 0 := by omega
  refine ⟨a,ha,?_,?_⟩
  · unfold e at one
    omega
  · intro b hb ba
    have low := many b hb
    have eq := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero b
      (mem_erase.mpr ⟨ba,hb⟩)
    unfold e at eq
    omega

variable (h : Flat A s 2)
include h

theorem triple_line (adj : y ∈ far A x) (j : Fin 4) :
    ∃ a, x ∉ line A (j,a) ∧ y ∉ line A (j,a) ∧ (B A x y ∩ line A (j,a)).card = 3 ∧
      ∀ z ∈ B A x y, A j z ≠ a →
        (2 : ℂ)*crossTerm s x y z = inner ℂ (s x) (s y) := by
  let S := univ \ ({A j x,A j y} : Finset (Fin 7))
  let f (c) := (B A x y ∩ line A (j,c)).card
  have mem (a) : a ∈ S ↔ x ∉ line A (j,a) ∧ y ∉ line A (j,a) := by
    simp [S,mem_line,ne_comm]
  have size : S.card = 5 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),
      card_pair (mem_far.mp (far_symm.mp adj) j),card_univ,Fintype.card_fin]
  have total : ∑ c ∈ S, f c = 11 := by
    have eq : ∑ c ∈ S, f c = ∑ c, f c := by
      apply sum_subset (subset_univ _)
      intro c _ hc
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hb,hl⟩ := mem_inter.mp hz
      exact hc ((mem c).mpr ⟨fun xl => through_not_far xl hl (mem_B.mp hb).1,
        fun yl => through_not_far yl hl (mem_B.mp hb).2⟩)
    rw [eq]
    unfold f
    rw [count_parallel,h.oa.adj_size (t := 3) (by decide) (by decide) adj]
  have many (a) (ha : a ∈ S) : 2 ≤ f a :=
    h.terms_min adj ((mem _).mp ha).1 ((mem _).mp ha).2
  obtain ⟨a,ha,card,other⟩ := eleven S f size many total
  refine ⟨a,((mem _).mp ha).1,((mem _).mp ha).2,card,?_⟩
  intro z hz ne
  have zs : A j z ∈ S := mem_sdiff.mpr ⟨mem_univ _,fun bad =>
    (mem_insert.mp bad).elim (mem_far.mp (mem_B.mp hz).1 j)
      (fun he => mem_far.mp (mem_B.mp hz).2 j (mem_singleton.mp he))⟩
  obtain ⟨hx,hy⟩ := (mem _).mp zs
  simpa only [Nat.cast_ofNat] using h.phase_on_line adj hx hy (other _ zs ne)
    (mem_inter.mpr ⟨hz,mem_through.mpr rfl⟩)

/-- The triple of one direction can meet the exceptional line of a
second direction in at most one point. The remaining term would be zero. -/
theorem contradiction_of_pair (adj : y ∈ far A x) : False := by
  obtain ⟨a,hx,hy,three,_⟩ := triple_line h adj 0
  obtain ⟨b,_,_,_,good⟩ := triple_line h adj 1
  let S := B A x y ∩ line A (0,a)
  have pick : ∃ w ∈ S, ∀ z ∈ S, A 1 z = b → z = w := by
    by_cases some : ∃ w ∈ S, A 1 w = b
    · obtain ⟨w,hw,wb⟩ := some
      refine ⟨w,hw,fun z hz zb => h.oa.eq_of_two (show (0 : Fin 4) ≠ 1 by decide)
        ((mem_line.mp (mem_inter.mp hz).2).trans (mem_line.mp (mem_inter.mp hw).2).symm)
        (zb.trans wb.symm)⟩
    · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by unfold S; omega)
      exact ⟨w,hw,fun z hz zb => False.elim (some ⟨z,hz,zb⟩)⟩
  obtain ⟨w,hw,unique⟩ := pick
  have eq (z) (hz : z ∈ S.erase w) :
      2 * crossTerm s x y z = inner ℂ (s x) (s y) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact good z (mem_inter.mp mem).1 (fun e => ne (unique z mem e))
  have sum : ∑ z ∈ S, 2 * crossTerm s x y z = 2 * inner ℂ (s x) (s y) := by
    rw [← mul_sum,h.on_line hx hy]
  change S.card = 3 at three
  rw [← sum_erase_add _ _ hw,sum_congr rfl eq,sum_const,card_erase_of_mem hw,three,
    nsmul_eq_mul] at sum
  norm_num at sum
  apply h.both (mem_inter.mp hw).1
  exact sum

theorem no_flat : False := by
  let x : Cell 7 := (0,0)
  have pos : 0 < (far A x).card := by rw [h.oa.far_card h.two]; decide
  obtain ⟨y,hy⟩ := card_pos.mp pos
  exact contradiction_of_pair h hy

end Nonclassical.Seven
