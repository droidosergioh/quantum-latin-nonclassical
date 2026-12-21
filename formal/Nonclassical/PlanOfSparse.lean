module

public import Nonclassical.SupportCodes
public import Nonclassical.SwitchPlan

/-!
# Extracting a finite switch plan from a sparse completion

The reference line supplies the unswitched labels. An actual mate of a
basis point is unique. The flag says that both coordinates are used.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l : Line d n}
    {x y z w : Cell n} {f : Cell n → Cell n}

def partner (A : Table d n) (s : Square n) (l : Line d n) (x : Cell n) : Cell n := by
  classical
  exact if h : ∃ y, Mates A s l x y then h.choose else x

def mixed (A : Table d n) (s : Square n) (l : Line d n) (z : Cell n) : Bool :=
  decide (1 < (components A s z l).card)

lemma mixed_iff : mixed A s l z = true ↔ 1 < (components A s z l).card := by simp [mixed]

lemma partner_ne (ne : partner A s l x ≠ x) : Mates A s l x (partner A s l x) := by
  classical
  by_cases some : ∃ y, Mates A s l x y
  · rw [partner,dite_eq_left some]
    exact some.choose_spec
  · exact (ne (by simp [partner,some])).elim

lemma partner_line (s : Square n) (hx : x ∈ line A l) : partner A s l x ∈ line A l := by
  by_cases eq : partner A s l x = x
  · rwa [eq]
  · exact (partner_ne eq).on_line.2

lemma Matching.partner_eq (m : Matching A s l) (pair : Mates A s l x y) :
    partner A s l x = y := by
  classical
  have some := show ∃ y, Mates A s l x y from ⟨y,pair⟩
  rw [partner,dite_eq_left some]
  exact m x _ y some.choose_spec pair

lemma Matching.involution (m : Matching A s l) : Function.Involutive (partner A s l) := by
  intro x
  by_cases eq : partner A s l x = x
  · rw [eq,eq]
  · exact m.partner_eq (partner_ne eq).symm

lemma mixed_at_shared (h : Completion A s) (c : Collinear A z w)
    (xz : x ∈ components A s z l) (xw : x ∈ components A s w l) : mixed A s l z = true := by
  apply mixed_iff.mpr
  by_contra! only
  have hit := hit_of_unique h xz xw (fun a ha _ => card_le_one.mp only a ha x xz)
  exact mass_ne.mp hit (h.orthogonal c)

namespace Labeling
variable (lab : Labeling A s l f)
include lab

lemma support_eq (m : Matching A s l) (z : Cell n) :
    components A s z l =
      if mixed A s l z then {f z,partner A s l (f z)} else {f z} := by
  have hz := lab.mem z
  split
  · rename_i flag
    have many := mixed_iff.mp flag
    obtain ⟨y,hy,ne⟩ := exists_mem_ne many (f z)
    have pair : Mates A s l (f z) y := ⟨ne.symm,z,hz,hy⟩
    rw [m.partner_eq pair,m.whole_block hz many]
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (self_block (lab.on_line z))
        (singleton_subset_iff.mpr (mem_block.mpr ⟨pair.on_line.2,Or.inr pair⟩))
    · rw [card_pair pair.1]
      rcases m.size (lab.on_line z) with e | e <;> omega
  · rename_i flag
    have le := le_of_not_gt (mt mixed_iff.mpr flag)
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
      (by rw [card_singleton]; exact le)).symm

lemma same_code (m : Matching A s l) (z w : Cell n) :
    ray (s z) = ray (s w) ↔ f z = f w ∧ mixed A s l z = mixed A s l w := by
  constructor
  · intro eq
    have same := components_congr eq A l
    exact ⟨(lab.same z w same).mpr eq,by rw [mixed,mixed,same]⟩
  · rintro ⟨same,flag⟩
    have eq : components A s z l = components A s w l := by
      rw [lab.support_eq m,lab.support_eq m,same,flag]
    exact (lab.same z w eq).mp same

lemma used (h : Completion A s) (small : Sparse A s) (hx : x ∈ line A l) :
    partner A s l x ≠ x ↔ ∃ z, f z = x ∧ mixed A s l z = true := by
  constructor
  · intro ne
    obtain ⟨diff,z,xz,yz⟩ := partner_ne ne
    let k := (l.1,A l.1 z)
    obtain ⟨w,hw⟩ := (lab.bijective h small k).surjective ⟨x,mem_line.mp hx⟩
    have fw : f w.val = x := congrArg Subtype.val hw
    refine ⟨w.val,fw,?_⟩
    by_cases eq : w.val = z
    · rw [eq]
      exact mixed_iff.mpr (one_lt_card.mpr ⟨_,xz,_,yz,diff⟩)
    · exact mixed_at_shared h ⟨eq,l.1,w.property⟩ (by rw [← fw]; exact lab.mem _) xz
  · rintro ⟨z,rfl,flag⟩
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (mixed_iff.mp flag) (f z)
    rw [(small.matching h l).partner_eq ⟨ne.symm,z,lab.mem z,hy⟩]
    exact ne

lemma flag_of_partner (h : Completion A s) (m : Matching A s l) (c : Collinear A z w)
    (eq : partner A s l (f z) = f w) (flag : mixed A s l z = true) :
    mixed A s l w = true := by
  have wz : f w ∈ components A s z l := by simp [lab.support_eq m z,flag,eq]
  exact mixed_at_shared h ⟨c.1.symm,by obtain ⟨j,hj⟩ := c.2; exact ⟨j,hj.symm⟩⟩
    (lab.mem w) wz

lemma cut (h : Completion A s) (m : Matching A s l) (c : Collinear A z w)
    (eq : partner A s l (f z) = f w) : mixed A s l z = mixed A s l w := by
  have rev : partner A s l (f w) = f z := by rw [← eq,m.involution (f z)]
  have wc : Collinear A w z := ⟨c.1.symm,by obtain ⟨j,hj⟩ := c.2; exact ⟨j,hj.symm⟩⟩
  exact Bool.eq_iff_iff.mpr ⟨lab.flag_of_partner h m c eq,lab.flag_of_partner h m wc rev⟩

end Labeling

/-- The selected reference basis and the exact coordinates of every
cell, including the distinction between an axis and a changed plane. -/
def Uses (A : Table d n) (s : Square n) (l : Line d n)
    (L : Symbols n) (m : Fin n → Fin n) (b : Cell n → Bool) : Prop :=
  ∃ e : Fin n ≃ Fiber A l, ∀ z,
    components A s z l =
      if b z then {(e (L z)).val,(e (m (L z))).val} else {(e (L z)).val}

theorem plan_of_sparse (oa : IsOA A) (nd : n ≤ 2*d) (h : Completion A s)
    (small : Sparse A s) (l : Line d n) :
    ∃ (L : Symbols n) (m : Fin n → Fin n) (b : Cell n → Bool),
      IsPlan A L m b ∧ Encodes s L b ∧ Uses A s l L m b := by
  have matching := small.matching h l
  obtain ⟨f,lab⟩ := matching.labeling h oa nd
  let e := Fintype.equivFinOfCardEq (h.fiber_card l)
  let g (z) : Fiber A l := ⟨f z,mem_line.mp (lab.on_line z)⟩
  let p (x : Fiber A l) : Fiber A l :=
    ⟨partner A s l x.val,mem_line.mp (partner_line s (mem_line.mpr x.property))⟩
  let L (z) := e (g z)
  let m (i) := e (p (e.symm i))
  have eqLabel (z w) : L z = L w ↔ f z = f w :=
    ⟨fun eq => congrArg Subtype.val (e.injective eq),fun eq =>
      congrArg e (Subtype.ext eq)⟩
  have eqMate (z) : m (L z) = e (p (g z)) := by simp [m,L]
  refine ⟨L,m,mixed A s l,?_,?_,?_⟩
  · constructor
    · exact fun k => e.bijective.comp (lab.bijective h small k)
    · intro i
      have inv : p (p (e.symm i)) = e.symm i :=
        Subtype.ext (matching.involution (e.symm i).val)
      simp only [m,Equiv.symm_apply_apply,inv,Equiv.apply_symm_apply]
    · intro i
      let x := e.symm i
      have xl : x.val ∈ line A l := mem_line.mpr x.property
      have gx : g x.val = x := Subtype.ext (lab.reference h xl)
      refine ⟨x.val,?_,?_⟩
      · exact (congrArg e gx).trans (e.apply_symm_apply i)
      · simp [mixed,h.reference xl]
    · intro i
      obtain ⟨x,rfl⟩ := e.surjective i
      have xl : x.val ∈ line A l := mem_line.mpr x.property
      have ne : m (e x) ≠ e x ↔ partner A s l x.val ≠ x.val := by
        rw [show m (e x) = e (p x) by simp [m],Ne,Equiv.apply_eq_iff_eq,
          Subtype.ext_iff]
      rw [ne,lab.used h small xl]
      exact exists_congr fun z =>
        and_congr_left fun _ => ⟨fun hz => congrArg e (Subtype.ext hz),
          fun hz => congrArg Subtype.val (e.injective hz)⟩
    · intro z w c eq
      rw [eqMate] at eq
      exact lab.cut h matching c (congrArg Subtype.val (e.injective eq))
  · intro z w
    rw [eqLabel]
    exact lab.same_code matching z w
  · refine ⟨e.symm,fun z => ?_⟩
    rw [lab.support_eq matching z,eqMate]
    simp only [L,Equiv.symm_apply_apply]
    rfl

end Nonclassical.Incidence
