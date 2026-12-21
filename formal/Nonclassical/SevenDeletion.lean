module

public import Nonclassical.SevenTransitions
public import Nonclassical.ParallelLines

/-! # The direct deletion count when one ray is full

An alternative to averaging the six transitions. The row direction is
identified explicitly inside the array obtained from the other outputs.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Seven
open Finset Transition Incidence
variable {v : Family 3 7} {i : Fin 3} {s : Square 7} {r p : Fin 7}
  {A : Table 4 7} {j : Fin 4} {x : Cell 7}

def openCols (A : Table 4 7) (x : Cell 7) (r : Fin 7) :=
  univ.filter (fun a => (r,a) ∈ far A x)

lemma openCols_size (oa : IsOA A) (rows : A j = Prod.fst) (ne : x.1 ≠ r) :
    (openCols A x r).card = 4 := by
  let f (a : Fin 7) : Cell 7 := (r,a)
  have miss : x ∉ line A (j,r) := fun h => ne (by simpa only [rows] using (show A j x = r from mem_line.mp h))
  have eq : (openCols A x r).image f = far A x ∩ line A (j,r) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨(mem_filter.mp ha).2,mem_line.mpr (show A j (f a) = r by rw [rows])⟩
    · intro hz
      obtain ⟨e,hl⟩ := mem_inter.mp hz
      have fst : z.1 = r := by simpa only [rows] using (show A j z = r from mem_line.mp hl)
      refine mem_image.mpr ⟨z.2,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext fst.symm rfl⟩
      rwa [← fst]
  have inj : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  rw [← card_image_of_injective _ inj,eq,oa.far_on_line (by decide) _ miss]

lemma deleted (h : IsFamily v) (oa : IsOA A) (comp : Completion A (v i))
    (rows : A j = Prod.fst) (ne : r ≠ p) {a b : Fin 7} (ha : a ∈ kept (v i) r)
    (hb : b ∈ fullCols (v i) p) (hit : a ∈ openCols A (p,b) r) :
    (support (v i) (r,a) p).card = 3 := by
  have inside : insert b (support (v i) (r,a) p) ⊆ openCols A (r,a) p := by
    intro c hc
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hc with rfl|e
    · exact far_symm.mp (mem_filter.mp hit).2
    exact comp.hit_far (fun eq => ne (congrArg Prod.fst eq)) (mem_support.mp e)
  have miss : b ∉ support (v i) (r,a) p := fun e =>
    kept_iff.mp (kept_sub (h.square i) ha p e) (mem_fullCols.mp hb)
  have le := card_le_card inside
  rw [card_insert_of_notMem miss,openCols_size oa rows ne] at le
  have lo := kept_min h ne ha
  omega

/-- Each pair of rows requires at least three triples if one ray is full. -/
theorem deletion_triples (h : IsFamily v) (nc : IsNonclassical (v i))
    (one : (fullRays (v i)).card = 1) (ne : r ≠ p) :
    3 ≤ (triples (transition (v i) r p) (kept (v i) r)).card := by
  obtain ⟨_,L,_,e⟩ := h.labels_outside (others_classical (by decide) h nc)
  obtain ⟨oa,comp⟩ := e.array h
  let A := outsideTable i L
  let row : ↥(competitors i) := ⟨.inr true,mem_competitors.mpr (by simp)⟩
  let j := (outsideIndex i).symm row
  have rows : A j = Prod.fst := by unfold A j outsideTable; rw [Equiv.apply_symm_apply]; rfl
  have full (u) : (fullCols (v i) u).card = 1 :=
    ((h.square i).fullRays_card _).symm.trans one
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (fullCols (v i) p).card by rw [full]; decide)
  let T := openCols A (p,b) r
  let H := kept (v i) r
  have sub : T ∩ H ⊆ triples (transition (v i) r p) H := by
    intro a ha
    obtain ⟨aT,aH⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨aH,by rw [transition_row,deleted h oa comp rows ne aH hb aT]⟩
  have ct : T.card = 4 := openCols_size oa rows ne.symm
  have ch : H.card = 6 := by unfold H; rw [kept_card (h.square i),one]
  have le : (T ∪ H).card ≤ 7 := (card_le_univ _).trans (Fintype.card_fin _).le
  have total := card_union_add_card_inter T H
  exact le_trans (by omega : 3 ≤ (T ∩ H).card) (card_le_card sub)

theorem no_one_by_deletion (h : IsFamily v) (nc : IsNonclassical (v i)) :
    (fullRays (v i)).card ≠ 1 := by
  intro one
  have card (r) : (kept (v i) r).card = 6 := by rw [kept_card (h.square i),one]
  have large : Large (kept (v i) 0) (kept (v i) 1) :=
    ⟨(card 0).ge,(card 0).le.trans (by decide),(card 0).trans (card 1).symm⟩
  have big := deletion_triples h nc one (show (0 : Fin 7) ≠ 1 by decide)
  have small := (window h i (by decide : (0 : Fin 7) ≠ 1)).triple_count large
  omega

end Nonclassical.Seven
