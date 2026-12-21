module

public import Nonclassical.Species
public import Mathlib.Data.Finset.Sym

/-!
# An invariant of species for the coverage check

Nested multisets record exactly the data of the successive sorts. Each
line uses unordered distinct pairs without repetition. No converse to
invariance is assumed.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n p k : ℕ} {A A' : Table d n}

def unordered (A : Table d n) (l : Line d n) : Finset (Sym2 (Cell n)) :=
  (line A l).sym2.filter (fun q => ¬ q.IsDiag)

lemma mem_unordered {l : Line d n} {x y : Cell n} :
    Sym2.mk x y ∈ unordered A l ↔ x ∈ line A l ∧ y ∈ line A l ∧ x ≠ y := by
  simp [unordered,and_assoc]

def record (A : Table d n) (x y : Cell n) : Multiset ℕ :=
  univ.val.map (fun l : Line d n => (B A x y ∩ line A l).card)

def pairRecord (A : Table d n) : Sym2 (Cell n) → Multiset ℕ :=
  Sym2.lift ⟨record A,fun x y => by
    have eq : B A x y = B A y x := inter_comm _ _
    simp only [record,eq]⟩

def lineRecord (A : Table d n) (l : Line d n) : Multiset (Multiset ℕ) :=
  (unordered A l).val.map (pairRecord A)

def classRecord (A : Table d n) (j : Fin d) : Multiset (Multiset (Multiset ℕ)) :=
  univ.val.map (fun b => lineRecord A (j,b))

def signature (A : Table d n) : Multiset (Multiset (Multiset (Multiset ℕ))) :=
  univ.val.map (classRecord A)

private lemma bag_congr {I J R : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (f : I → R) (g : J → R) (h : ∀ i, f i = g (e i)) :
    univ.val.map f = univ.val.map g := by
  conv_rhs => rw [← map_univ_equiv e,map_val,Multiset.map_map]
  exact Multiset.map_congr rfl (fun i _ => h i)

namespace Relabel
variable (e : Relabel A A')

lemma map_line (l : Line d n) : (line A l).map e.point.toEmbedding = line A' (e.rows l) := by
  ext z
  obtain ⟨w,rfl⟩ := e.point.surjective z
  rw [mem_map_equiv,Equiv.symm_apply_apply,e.on_line]

lemma map_pairs (l : Line d n) :
    (unordered A l).map e.point.toEmbedding.sym2Map = unordered A' (e.rows l) := by
  rw [unordered,unordered,← e.map_line,sym2_map,filter_map]
  congr 1
  apply filter_congr
  intro q _
  exact not_congr (Sym2.isDiag_map (z := q) e.point.injective).symm

lemma map_hits (x y : Cell n) (l : Line d n) :
    (B A x y ∩ line A l).card =
      (B A' (e.point x) (e.point y) ∩ line A' (e.rows l)).card := by
  rw [← card_map e.point.toEmbedding]
  congr 1
  ext z
  obtain ⟨w,rfl⟩ := e.point.surjective z
  rw [mem_map_equiv,Equiv.symm_apply_apply,mem_inter,mem_inter,e.B_iff,e.on_line]

lemma map_pairRecord (q : Sym2 (Cell n)) :
    pairRecord A q = pairRecord A' (e.point.toEmbedding.sym2Map q) := by
  induction q using Sym2.ind with
  | mk x y =>
    change record A x y = record A' (e.point x) (e.point y)
    exact bag_congr e.rows _ _ (e.map_hits x y)

lemma map_lineRecord (l : Line d n) : lineRecord A l = lineRecord A' (e.rows l) := by
  rw [lineRecord,lineRecord,← e.map_pairs,map_val,Multiset.map_map]
  exact Multiset.map_congr rfl (fun q _ => e.map_pairRecord q)

lemma map_classRecord (j : Fin d) : classRecord A j = classRecord A' (e.coord j) :=
  bag_congr (e.label j) _ _ (fun b => e.map_lineRecord (j,b))

include e in
theorem signature_eq : signature A = signature A' :=
  bag_congr e.coord _ _ e.map_classRecord

end Relabel

/-- Distinguishing the proposed representatives suffices. The invariant
need not classify arbitrary arrays. -/
theorem covers_of_records (R : Fin k → Table d n) (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species d n) ≤ k) : Covers R := by
  apply covers_of_count R legal _ bound
  rintro i j ⟨e⟩
  exact different e.signature_eq

theorem rankTest_of_records (R : Fin k → Table d n) (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (bound : Nat.card (Species d n) ≤ k) (l : Line d n)
    (tests : ∀ i, OnLine (R i) l (FullRank (ZMod p) (R i))) : RankTest p d n :=
  (covers_of_records R legal different bound).fixed_line l tests

end Nonclassical.Incidence
