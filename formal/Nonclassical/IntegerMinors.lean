module

public import Nonclassical.RankMinors
public import Nonclassical.KernelColumns

/-! # Exact kernel positions by comparing ranks after deletion -/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
variable {I J : Type*}

lemma SmallMinors.delete {M : Matrix I J ℤ} {p : ℕ} (h : SmallMinors M p) (j : J) :
    SmallMinors (deleteColumn M j) p := by
  intro r rows cols
  exact h r rows (cols.trans (Function.Embedding.subtype (· ≠ j)))

section Kernel
variable [Finite I] [Fintype J]

theorem live_charZero (M : Matrix I J ℤ) (K L : Type*) [Field K] [Field L]
    [CharZero K] [CharZero L] (j : J) :
    Live (M.map (fun x => (x : K))) j ↔ Live (M.map (fun x => (x : L))) j := by
  classical
  rw [live_iff_rank,live_iff_rank,rank_charZero M K L]
  exact iff_of_eq (congrArg (fun r => r = (M.map (fun x => (x : L))).rank)
    (rank_charZero (deleteColumn M j) K L))

theorem SmallMinors.live_iff {p : ℕ} [Fact p.Prime] {M : Matrix I J ℤ}
    (h : SmallMinors M p) (K : Type*) [Field K] [CharZero K] (j : J) :
    Live (M.map (fun x => (x : K))) j ↔ Live (M.map (fun x => (x : ZMod p))) j := by
  classical
  rw [live_iff_rank,live_iff_rank,h.rank_eq K]
  exact iff_of_eq (congrArg (fun r => r = (M.map (fun x => (x : ZMod p))).rank)
    ((h.delete j).rank_eq K))

end Kernel

theorem possible_rat_iff {n d : ℕ} (A : Table d n) (z x y : Cell n) :
    Possible ℚ A z x y ↔ Possible ℂ A z x y :=
  exists_congr (fun _ => live_charZero (incidence A x y) ℚ ℂ _)

theorem possible_mod_iff {n d p : ℕ} [Fact p.Prime] (A : Table d n) (z x y : Cell n)
    (small : SmallMinors (incidence A x y) p) :
    Possible ℂ A z x y ↔ Possible (ZMod p) A z x y :=
  exists_congr (fun _ => small.live_iff ℂ _)

end Nonclassical.Incidence
