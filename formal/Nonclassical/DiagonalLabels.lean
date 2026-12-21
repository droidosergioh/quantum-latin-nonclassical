module

public import Nonclassical.ParallelEight

/-! # The transverse pair with column labels aligned -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Four
open Finset
variable {A : Table 5 8} {s : Square 8}

/-- A label for each of the seven noncentral points on both lines.
The third coordinate identifies the two points in each column. -/
structure Diagonal (A : Table 5 8) (o : Cell 8) (f g : Fin 7 → Cell 8) : Prop where
  inj : Function.Injective f
  on_diag : ∀ i, A 1 (f i) = A 1 o
  off : ∀ i, A 0 (f i) ≠ A 0 o
  columns : ∀ i, A 2 (f i) = A 2 (g i)
  bij : Function.Injective g
  row : univ.image g = (line A (0,A 0 o)).erase o

theorem label_diagonal (oa : IsOA A) (o : Cell 8) :
    ∃ f g, Diagonal A o f g := by
  let T := (line A (1,A 1 o)).erase o
  have card : T.card = 7 := by
    unfold T
    rw [card_erase_of_mem (mem_through.mpr rfl),oa.line_card (by decide)]
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans card)).symm
  let f (i) := (e i).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have onT (i) : A 1 (f i) = A 1 o := mem_through.mp (mem_erase.mp (e i).property).2
  have off (i) : A 0 (f i) ≠ A 0 o := fun h =>
    (mem_erase.mp (e i).property).1 (oa.eq_of_two (by decide : (0 : Fin 5) ≠ 1) h (onT i))
  have distinct : Function.Injective (fun i => A 2 (f i)) :=
    fun i j he => inj (oa.eq_of_two (by decide : (1 : Fin 5) ≠ 2)
      ((onT i).trans (onT j).symm) he)
  choose g hg using fun i => (oa 0 2 (by decide)).surjective (A 0 o,A 2 (f i))
  have gl (i) : A 0 (g i) = A 0 o := congrArg Prod.fst (hg i)
  have col (i) : A 2 (f i) = A 2 (g i) := (congrArg Prod.snd (hg i)).symm
  have bij : Function.Injective g := fun i j he =>
    distinct ((col i).trans ((congrArg (A 2) he).trans (col j).symm))
  refine ⟨f,g,inj,onT,off,col,bij,?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,mem_through.mpr (gl i)⟩
    intro eq
    exact (mem_erase.mp (e i).property).1 (oa.eq_of_two (by decide : (1 : Fin 5) ≠ 2)
      (onT i) ((col i).trans (congrArg (A 2) eq)))
  · rw [card_erase_of_mem (mem_through.mpr rfl),oa.line_card (by decide),
      card_image_of_injective _ bij,card_univ,Fintype.card_fin]

namespace Diagonal
variable {o : Cell 8} {f g : Fin 7 → Cell 8} (e : Diagonal A o f g)

include e in
lemma onL (j) : g j ∈ line A (0,A 0 o) :=
  (mem_erase.mp (show g j ∈ (line A (0,A 0 o)).erase o by
    rw [← e.row]; exact mem_image_of_mem _ (mem_univ j))).2

include e in
lemma miss (i) : f i ∉ line A (0,A 0 o) := mt mem_through.mp (e.off i)

include e in
lemma absent (i) : o ∉ far A (f i) := fun h => mem_far.mp h 1 (e.on_diag i).symm

variable (h : Tight A s 2)
include h e

lemma swap_zero (i j) (no : g j ∉ far A (f i)) : g i ∉ far A (f j) := by
  by_cases eq : i = j
  · subst j
    exact no
  have diff : A 2 (f i) ≠ A 2 (g j) := fun he => eq (e.inj
    (h.oa.eq_of_two (by decide : (1 : Fin 5) ≠ 2)
      ((e.on_diag i).trans (e.on_diag j).symm) (he.trans (e.columns j).symm)))
  have along : f j ∉ far A (f i) :=
    fun hit => mem_far.mp hit 1 ((e.on_diag j).trans (e.on_diag i).symm)
  exact fun hit => rectangle h (e.columns i) (e.columns j).symm diff no
    (through_not_far (e.onL i) (e.onL j)) along (far_symm.mp hit)

lemma sum_positions (i j) :
    (univ.filter fun k => g k ∈ far A (f i) ∧ g k ∈ far A (f j)).card =
      if i = j then 4 else 2 := by
  let L : Line 5 8 := (0,A 0 o)
  have eq : (univ.filter fun k => g k ∈ far A (f i) ∧ g k ∈ far A (f j)).image g =
      B A (f i) (f j) ∩ line A L := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_B.mpr (mem_filter.mp hk).2,e.onL k⟩
    · intro hz
      obtain ⟨hb,hl⟩ := mem_inter.mp hz
      have ne : z ≠ o := fun ez => e.absent i (ez ▸ (mem_B.mp hb).1)
      have mem : z ∈ univ.image g := by rw [e.row]; exact mem_erase.mpr ⟨ne,hl⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,mem_B.mp hb⟩,rfl⟩
  rw [← card_image_of_injective _ e.bij,eq]
  split
  · rename_i ij
    subst j
    rw [B,inter_self,size h (e.miss i)]
  · rename_i ij
    exact transverse h (e.miss i) (e.miss j) (e.inj.ne ij)
      (show (1 : Fin 5) ≠ 0 by decide) ((e.on_diag i).trans (e.on_diag j).symm)

end Diagonal
end Nonclassical.Incidence.Four
