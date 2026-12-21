module

public import Nonclassical.EightSupports

/-! # The two complementary 4 by 4 blocks on each pair of parallels -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.Four

open Finset
variable {A : Table 5 8} {s : Square 8}

theorem blocks (h : Tight A s 2) (j : Fin 5) {a b : Fin 8} (diff : a ≠ b) :
    ∃ U V : Finset (Cell 8), U ⊆ line A (j,a) ∧ V ⊆ line A (j,b) ∧
      U.card = 4 ∧ V.card = 4 ∧
      ∀ x ∈ line A (j,a), ∀ y ∈ line A (j,b), y ∈ far A x ↔ (x ∈ U ↔ y ∈ V) := by
  let L := line A (j,a)
  let M := line A (j,b)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < M.card by unfold M; rw [h.oa.line_card h.two]; decide)
  have miss {y} (hy : y ∈ M) : y ∉ L := fun e => diff ((mem_line.mp e).symm.trans (mem_line.mp hy))
  let U := far A p ∩ L
  have count : U.card = 4 := size h (miss hp)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by omega)
  have off : z ∉ M := fun e => miss e (mem_inter.mp hz).2
  let V := far A z ∩ M
  refine ⟨U,V,inter_subset_right,inter_subset_right,count,size h off,?_⟩
  intro x hx y hy
  have same : A j p = A j y := (mem_line.mp hp).trans (mem_line.mp hy).symm
  have equiv : y ∈ V ↔ z ∈ far A y := by
    unfold V
    rw [mem_inter]
    exact ⟨fun e => far_symm.mp e.1,fun e => ⟨far_symm.mp e,hy⟩⟩
  have pos : y ∈ far A x ↔ x ∈ far A y ∩ L :=
    ⟨fun e => mem_inter.mpr ⟨far_symm.mp e,hx⟩,fun e => far_symm.mp (mem_inter.mp e).1⟩
  rw [pos,equiv]
  by_cases hit : z ∈ far A y
  · have eq : U = far A y ∩ L := parallel h (miss hp) same hz hit
    simp only [← eq,hit,iff_true]
  · have ne : U ≠ far A y ∩ L := fun eq => hit (mem_inter.mp (eq ▸ hz)).1
    have eq : far A y ∩ L = L \ U := complementary h (miss hp) (miss hy) same ne
    simp only [eq,mem_sdiff,show x ∈ L from hx,true_and,hit,iff_false]

end Nonclassical.Incidence.Four
