module

public import Nonclassical.Transition

/-!
# Unitary matrices with three nonzero entries on every line

An intersection of row supports has size zero or at least two. Because
each support has size three, nonempty intersection is transitive. The
resulting classes have sizes three or four. In order nine every class has
size three, giving independent row and column permutations into blocks.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
namespace Transition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}

structure Regular (M : Matrix ι ι ℂ) : Prop where
  unitary : M ∈ Matrix.unitaryGroup ι ℂ
  rows : ∀ i, (row M i).card = 3
  cols : ∀ a, (col M a).card = 3

def component (M : Matrix ι ι ℂ) (i : ι) : Finset ι := by
  classical
  exact univ.filter (fun k => (row M i ∩ row M k).Nonempty)

lemma mem_component {i k : ι} : k ∈ component M i ↔ (row M i ∩ row M k).Nonempty := by
  classical
  simp [component]

lemma component_symm {i k : ι} : k ∈ component M i ↔ i ∈ component M k := by
  rw [mem_component,mem_component,inter_comm]

lemma col_subset_component {i a : ι} (ha : a ∈ row M i) : col M a ⊆ component M i :=
  fun _ hk => mem_component.mpr ⟨a,mem_inter.mpr ⟨ha,transpose.mpr hk⟩⟩

namespace Regular
variable (h : Regular M)
include h

lemma self (i : ι) : i ∈ component M i := by
  rw [mem_component,inter_self,← card_pos,h.rows]
  decide

lemma meet {i k : ι} (hk : k ∈ component M i) : 2 ≤ (row M i ∩ row M k).card := by
  obtain ⟨a,ha⟩ := mem_component.mp hk
  exact meet_two h.unitary (h.rows i) (mem_inter.mp ha).1 (mem_inter.mp ha).2

lemma trans {i j k : ι} (hj : j ∈ component M i) (hk : k ∈ component M j) :
    k ∈ component M i := by
  have le := card_le_card (union_subset
    (inter_subset_right : row M i ∩ row M j ⊆ row M j)
    (inter_subset_left : row M j ∩ row M k ⊆ row M j))
  rw [h.rows] at le
  have left := h.meet hj
  have right := h.meet hk
  have count := card_union_add_card_inter (row M i ∩ row M j) (row M j ∩ row M k)
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < ((row M i ∩ row M j) ∩ (row M j ∩ row M k)).card by omega)
  simp only [mem_inter] at ha
  exact mem_component.mpr ⟨a,mem_inter.mpr ⟨ha.1.1,ha.2.2⟩⟩

lemma separate {i k : ι} (hk : k ∉ component M i) :
    Disjoint (component M i) (component M k) :=
  disjoint_left.mpr (fun _ hx hy => hk (h.trans hx (component_symm.mp hy)))

theorem component_size (i : ι) : 3 ≤ (component M i).card ∧ (component M i).card ≤ 4 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (row M i).card by rw [h.rows]; decide)
  have low := card_le_card (col_subset_component ha)
  rw [h.cols] at low
  refine ⟨low,?_⟩
  have total := incidences M (component M i) (row M i)
  have each (b) (hb : b ∈ row M i) : (component M i ∩ col M b).card = 3 := by
    rw [inter_eq_right.mpr (col_subset_component hb), h.cols]
  rw [sum_congr rfl each, sum_const, Nat.nsmul_eq_mul, h.rows] at total
  have lt := sum_lt_sum (s := component M i) (f := fun _ => 2)
    (g := fun j => (row M i ∩ row M j).card) (fun _ hj => h.meet hj)
    ⟨i,h.self i,by rw [inter_self,h.rows]; decide⟩
  rw [sum_const,Nat.nsmul_eq_mul,total] at lt
  omega

variable (nine : Fintype.card ι = 9)
include nine

/-- A class of four would leave five indices. Removing a second class
would then leave one or two, too few for any further class. -/
theorem component_three (i : ι) : (component M i).card = 3 := by
  have size := h.component_size i
  by_contra hn
  have four : (component M i).card = 4 := by omega
  have total : (univ : Finset ι).card = 9 := card_univ.trans nine
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show (component M i).card < (univ : Finset ι).card by omega)
  have ks := h.component_size k
  have union := card_union_of_disjoint (h.separate hk)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (component M i ∪ component M k).card < (univ : Finset ι).card by omega)
  have js := h.component_size j
  have dis := disjoint_union_left.mpr
    ⟨h.separate (fun he => hj (mem_union_left _ he)),
     h.separate (fun he => hj (mem_union_right _ he))⟩
  have le := card_le_univ (component M i ∪ component M k ∪ component M j)
  rw [card_union_of_disjoint dis,nine] at le
  omega

lemma component_eq_col {i a : ι} (ha : a ∈ row M i) : component M i = col M a := by
  apply Eq.symm
  exact eq_of_subset_of_card_le (col_subset_component ha)
    (by rw [h.component_three nine,h.cols])

/-- Two rows meeting in one or more positions have identical supports. -/
theorem same {i k a : ι} (hi : a ∈ row M i) (hk : a ∈ row M k) : row M i = row M k := by
  have eq := (h.component_eq_col nine hi).trans (h.component_eq_col nine hk).symm
  apply eq_of_subset_of_card_le _ (by rw [h.rows,h.rows])
  intro b hb
  apply transpose.mpr
  rw [← h.component_eq_col nine hb, eq]
  exact h.self k

end Regular

/-- Number each fibre independently while retaining its label. -/
private lemma number_fibres {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (size : ∀ b, (univ.filter (fun a => f a = b)).card = 3) :
    ∃ e : α ≃ β × Fin 3, ∀ a, (e a).1 = f a := by
  let g (b : β) : {a // f a = b} ≃ Fin 3 :=
    Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (size b))
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv g), fun _ => rfl⟩

/-- Lemma l:3regular. These two equivalences put the nonzero pattern
into three complete diagonal blocks of size three. -/
theorem regular_blocks (nine : Fintype.card ι = 9) (h : Regular M) :
    ∃ R C : ι ≃ Fin 3 × Fin 3, ∀ i a, M i a ≠ 0 ↔ (R i).1 = (C a).1 := by
  let L := univ.image (row M)
  let r (i : ι) : ↥L := ⟨row M i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have onto : Function.Surjective r := by
    rintro ⟨J,hJ⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hJ
    exact ⟨i,rfl⟩
  have hit (a : ι) : ∃ i, a ∈ row M i := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (col M a).card by rw [h.cols]; decide)
    exact ⟨i,transpose.mpr hi⟩
  choose g hg using hit
  let c (a : ι) := r (g a)
  have link (i a : ι) : M i a ≠ 0 ↔ r i = c a := by
    rw [← mem_row]
    constructor
    · exact fun hi => Subtype.ext (h.same nine hi (hg a))
    · intro he
      have e : row M i = row M (g a) := congrArg Subtype.val he
      rw [e]
      exact hg a
  have rs (b : ↥L) : (univ.filter (fun i => r i = b)).card = 3 := by
    obtain ⟨j,rfl⟩ := onto b
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (row M j).card by rw [h.rows]; decide)
    rw [(link j a).mp (mem_row.mp ha)]
    have e : univ.filter (fun i => r i = c a) = col M a := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_col,link]
    rw [e,h.cols]
  have cs (b : ↥L) : (univ.filter (fun a => c a = b)).card = 3 := by
    obtain ⟨i,rfl⟩ := onto b
    have e : univ.filter (fun a => c a = r i) = row M i := by
      ext a
      simp only [mem_filter,mem_univ,true_and,mem_row,link]
      exact eq_comm
    rw [e,h.rows]
  obtain ⟨R,hR⟩ := number_fibres r rs
  obtain ⟨C,hC⟩ := number_fibres c cs
  have e := Fintype.card_congr R
  rw [Fintype.card_prod, Fintype.card_fin,nine] at e
  let lab := Fintype.equivFinOfCardEq (show Fintype.card ↥L = 3 by omega)
  let p := Equiv.prodCongr lab (Equiv.refl (Fin 3))
  refine ⟨R.trans p,C.trans p,?_⟩
  intro i a
  change M i a ≠ 0 ↔ lab (R i).1 = lab (C a).1
  rw [lab.injective.eq_iff,hR,hC,link]

end Transition
end Nonclassical
