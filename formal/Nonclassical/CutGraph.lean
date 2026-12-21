module

public import Nonclassical.TransversalCuts
public import Nonclassical.IncidenceSize

/-!
# Disconnected pairs at n = 2d

The two classes in a nontrivial cut have d points each on each side.
Every cross-class pair on the same side is collinear. Together with
the absence of edges within a class this gives two copies of K_(d,d).
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {L : Symbols n} {m : Fin n → Fin n} {b : Cell n → Bool}

def part (L : Symbols n) (b : Cell n → Bool) (i : Fin n) (v : Bool) : Finset (Cell n) :=
  univ.filter (fun z => L z = i ∧ b z = v)

lemma mem_part {i : Fin n} {v : Bool} {z : Cell n} :
    z ∈ part L b i v ↔ L z = i ∧ b z = v := by simp [part]

theorem Transversals.class_size (latin : Transversals A L) (a : Fin d) (i : Fin n) :
    (univ.filter (fun z => L z = i)).card = n := by
  let S := univ.filter (fun z => L z = i)
  have size (j : Fin n) : (S.filter (fun z => A a z = j)).card = 1 := by
    obtain ⟨z,hz⟩ := (latin (a,j)).surjective i
    have eq : L z.val = i := hz
    refine card_eq_one.mpr ⟨z.val,?_⟩
    ext w
    simp only [S,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨hw,aw⟩
      exact congrArg Subtype.val ((latin (a,j)).injective
        (a₁ := ⟨w,aw⟩) (a₂ := z) (hw.trans eq.symm))
    · rintro rfl
      exact ⟨eq,z.property⟩
  have split := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := A a)
    (fun _ _ => mem_univ _)
  rw [sum_const_nat (fun j _ => size j),card_univ,Fintype.card_fin,mul_one] at split
  exact split

namespace IsPlan
variable (plan : IsPlan A L m b)
include plan

lemma part_nonempty {i : Fin n} (ne : m i ≠ i) (v : Bool) : (part L b i v).Nonempty := by
  cases v
  · obtain ⟨z,hz⟩ := plan.base i
    exact ⟨z,mem_part.mpr hz⟩
  · obtain ⟨z,hz⟩ := (plan.used i).mp ne
    exact ⟨z,mem_part.mpr hz⟩

lemma neighbors {i : Fin n} {v : Bool} (oa : IsOA A) (ne : m i ≠ i)
    {x : Cell n} (hx : x ∈ part L b i v) :
    ∃ f : Fin d ↪ Cell n, ∀ a, f a ∈ part L b (m i) v ∧ Collinear A x (f a) := by
  obtain ⟨lx,bx⟩ := mem_part.mp hx
  have pick (a : Fin d) : ∃ y, A a y = A a x ∧ L y = m i := by
    obtain ⟨y,hy⟩ := (plan.latin (a,A a x)).surjective (m i)
    exact ⟨y.val,y.property,hy⟩
  choose f hf label using pick
  have diff (a) : x ≠ f a := by
    intro eq
    exact ne ((label a).symm.trans ((congrArg L eq.symm).trans lx))
  have inj : Function.Injective f := by
    intro a c eq
    by_contra ac
    exact diff a (oa.eq_of_two ac (hf a).symm (by rw [eq,hf c]))
  refine ⟨⟨f,inj⟩,fun a => ?_⟩
  have col : Collinear A x (f a) := ⟨diff a,a,(hf a).symm⟩
  exact ⟨mem_part.mpr ⟨label a,(plan.cut _ _ col (by rw [lx,label])).symm.trans bx⟩,col⟩

lemma part_lower (oa : IsOA A) {i : Fin n} (ne : m i ≠ i) (v : Bool) :
    d ≤ (part L b i v).card := by
  have diff : m (m i) ≠ m i := by rw [plan.paired i]; exact ne.symm
  obtain ⟨x,hx⟩ := plan.part_nonempty diff v
  obtain ⟨f,hf⟩ := plan.neighbors oa diff hx
  rw [plan.paired i] at hf
  conv_lhs => rw [← Fintype.card_fin d,← card_univ]
  exact card_le_card_of_injOn f (fun a _ => (hf a).1) f.injective.injOn

theorem part_card (oa : IsOA A) (nd : n = 2*d) {i : Fin n} (ne : m i ≠ i) (v : Bool) :
    (part L b i v).card = d := by
  have f := plan.part_lower oa ne false
  have t := plan.part_lower oa ne true
  have split : part L b i false ∪ part L b i true = univ.filter (fun z => L z = i) := by
    ext z
    cases flag : b z <;> simp [mem_part,flag]
  have dis : Disjoint (part L b i false) (part L b i true) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact Bool.false_ne_true ((mem_part.mp hz).2.symm.trans (mem_part.mp hz').2)
  have count := card_union_of_disjoint dis
  have pos : 0 < d := by have hi := i.isLt; omega
  rw [split,plan.latin.class_size ⟨0,pos⟩] at count
  cases v <;> omega

/-- On a paired union, edges join exactly opposite labels with equal
flag. Neither the axes nor any other pair enter this conclusion. -/
theorem complete_bipartite (oa : IsOA A) (nd : n = 2*d) {i : Fin n} (ne : m i ≠ i)
    {x y : Cell n} (hx : L x = i) (hy : L y = m i) :
    Collinear A x y ↔ b x = b y := by
  refine ⟨fun c => plan.cut _ _ c (by rw [hx,hy]),fun eq => ?_⟩
  obtain ⟨f,hf⟩ := plan.neighbors oa ne (mem_part.mpr ⟨hx,rfl⟩)
  have sub : univ.map f ⊆ part L b (m i) (b x) := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_map.mp hz
    exact (hf a).1
  have diff : m (m i) ≠ m i := by rw [plan.paired i]; exact ne.symm
  have all := eq_of_subset_of_card_le sub
    (by rw [plan.part_card oa nd diff,card_map,card_univ,Fintype.card_fin])
  have mem : y ∈ univ.map f := by
    rw [all]
    exact mem_part.mpr ⟨hy,eq.symm⟩
  obtain ⟨a,_,rfl⟩ := mem_map.mp mem
  exact (hf a).2

end IsPlan

end Nonclassical.Incidence
