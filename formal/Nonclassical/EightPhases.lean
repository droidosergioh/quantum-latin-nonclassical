module

public import Nonclassical.NeighbourFrame

/-! # The two opposite values on an orthogonal common-neighbour set -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Four
open Finset
open scoped Classical

lemma split_two {ι : Type} {S : Finset ι} {f : ι → ℂ}
    (size : S.card = 12) (zero : ∑ z ∈ S, f z = 0)
    (norm : ∀ z ∈ S, 4 * ‖f z‖ = 1)
    (large : ∀ z ∈ S, 5 ≤ (S.filter fun w => f w = f z).card) :
    ∃ a : ℂ, a ≠ 0 ∧ S.image f = {a,-a} ∧ (S.filter fun w => f w = a).card = 6 ∧
      (S.filter fun w => f w = -a).card = 6 := by
  let values := S.image f
  let count (a : ℂ) := (S.filter fun w => f w = a).card
  have maps : Set.MapsTo f (↑S : Set ι) (↑values : Set ℂ) :=
    fun z hz => mem_image_of_mem f hz
  have total : S.card = ∑ a ∈ values, count a := card_eq_sum_card_fiberwise maps
  have many (a) (ha : a ∈ values) : 5 ≤ count a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact large z hz
  have abs (a) (ha : a ∈ values) : 4 * ‖a‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact norm z hz
  have ne (a) (ha : a ∈ values) : a ≠ 0 := by
    intro eq
    have := abs a ha
    simp [eq] at this
  have le := sum_le_sum many
  rw [sum_const,Nat.nsmul_eq_mul,← total,size] at le
  have sum : ∑ a ∈ values, (count a : ℂ)*a = 0 := by
    have e := sum_fiberwise_of_maps_to (s := S) (t := values) (g := f) (fun z hz => maps hz) f
    rw [← zero,← e]
    apply sum_congr rfl
    intro a _
    rw [sum_congr rfl (fun z hz => (mem_filter.mp hz).2),sum_const,nsmul_eq_mul]
  have pos : 0 < values.card := card_pos.mpr
    ((card_pos.mp (show 0 < S.card by omega)).image f)
  have no : values.card ≠ 1 := by
    intro one
    obtain ⟨a,ha⟩ := card_eq_one.mp one
    have mem : a ∈ values := by rw [ha]; simp
    rw [ha,sum_singleton] at sum
    exact mul_ne_zero (show (count a : ℂ) ≠ 0 by
      exact_mod_cast (show count a ≠ 0 by have := many a mem; omega)) (ne a mem) sum
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show values.card = 2 by omega)
  have av : a ∈ values := by rw [eq]; simp
  have bv : b ∈ values := by rw [eq]; simp
  rw [eq,sum_pair ab] at sum total
  have equal := congrArg (fun z : ℂ => ‖z‖) (eq_neg_of_add_eq_zero_left sum)
  rw [norm_neg,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at equal
  have cnt : count a = count b := by
    have pos := norm_pos_iff.mpr (ne a av)
    have same : ‖b‖ = ‖a‖ := by linarith only [abs a av,abs b bv]
    rw [same] at equal
    exact_mod_cast mul_right_cancel₀ pos.ne' equal
  have ca : count a = 6 := by omega
  have cb : count b = 6 := by omega
  rw [ca,cb,← mul_add] at sum
  have opp := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp sum).resolve_left (by norm_num))
  exact ⟨a,ne a av,by rw [← opp]; exact eq,ca,by rw [← opp]; exact cb⟩

variable {A : Table 5 8} {s : Square 8} {x y z w : Cell 8} (h : Tight A s 2)
include h

theorem phases (col : Collinear A x y) :
    ∃ a : ℂ, a ≠ 0 ∧ (B A x y).image (crossTerm s x y) = {a,-a} ∧
      ((B A x y).filter fun w => crossTerm s x y w = a).card = 6 ∧
      ((B A x y).filter fun w => crossTerm s x y w = -a).card = 6 := by
  apply split_two (h.orthogonal_size col)
  · have e : ∑ z ∈ B A x y, crossTerm s x y z = ∑ z, crossTerm s x y z :=
      sum_subset (subset_univ _) fun _ _ no =>
        not_ne_iff.mp (fun hit => no (h.comp.cross_mem col hit))
    rw [e,h.comp.full_sum (0 : Fin 5),h.comp.orthogonal col,mul_zero]
  · intro z hz
    have e := h.toFlat.norm_cross hz
    norm_num at e
    exact e
  · intro z hz
    have sub : insert z (B A x y ∩ far A z) ⊆
        (B A x y).filter (fun w => crossTerm s x y w = crossTerm s x y z) := by
      refine insert_subset ?_ ?_
      · exact mem_filter.mpr ⟨hz,rfl⟩
      intro w hw
      obtain ⟨b,zw⟩ := mem_inter.mp hw
      exact mem_filter.mpr ⟨b,h.phase_pair hz b zw⟩
    have le := card_le_card sub
    rw [card_insert_of_notMem (fun e => far_ne (by decide : 0 < 5) (mem_inter.mp e).2 rfl),
      h.degree col hz] at le
    exact le

/-- Two points in the same class have a common neighbour. Thus the
two value classes are exactly the two components, both of diameter at most two. -/
theorem phase_connected (col : Collinear A x y) (hz : z ∈ B A x y) (hw : w ∈ B A x y) :
    crossTerm s x y z = crossTerm s x y w ↔
      ∃ u ∈ B A x y, u ∈ far A z ∧ u ∈ far A w := by
  constructor
  · intro same
    obtain ⟨a,_,eq,u,v⟩ := phases h col
    have count : ((B A x y).filter fun b => crossTerm s x y b = crossTerm s x y z).card = 6 := by
      have mem := mem_image_of_mem (crossTerm s x y) hz
      rw [eq,mem_insert,mem_singleton] at mem
      rcases mem with e|e
      · rw [e]; exact u
      · rw [e]; exact v
    have sub : (B A x y ∩ far A z) ∪ (B A x y ∩ far A w) ⊆
        (B A x y).filter fun b => crossTerm s x y b = crossTerm s x y z := by
      intro b hb
      rcases mem_union.mp hb with e|e
      · obtain ⟨m,f⟩ := mem_inter.mp e
        exact mem_filter.mpr ⟨m,h.phase_pair hz m f⟩
      · obtain ⟨m,f⟩ := mem_inter.mp e
        exact mem_filter.mpr ⟨m,(h.phase_pair hw m f).trans same.symm⟩
    have bound := card_le_card sub
    rw [count] at bound
    have sum := card_union_add_card_inter (B A x y ∩ far A z) (B A x y ∩ far A w)
    rw [h.degree col hz,h.degree col hw] at sum
    obtain ⟨p,hp⟩ := card_pos.mp
      (show 0 < ((B A x y ∩ far A z) ∩ (B A x y ∩ far A w)).card by omega)
    simp only [mem_inter] at hp
    exact ⟨p,hp.1.1,hp.1.2,hp.2.2⟩
  · rintro ⟨u,hu,zu,wu⟩
    exact (h.phase_pair hz hu zu).symm.trans (h.phase_pair hw hu wu)

end Nonclassical.Incidence.Four
