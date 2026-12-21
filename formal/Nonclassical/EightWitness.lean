module

public import Nonclassical.SwitchCatalogue

/-!
# An order-eight witness for the matching criterion

Use three binary coordinates. Multiplication by the polynomial variable
modulo X³+X+1 acts by shift. The four slopes preserve the last bit when
the first bit is toggled. No species identification is needed.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
namespace Eight.Example

abbrev Bits := ZMod 2 × ZMod 2 × ZMod 2

def shift (x : Bits) : Bits := (x.2.2,x.1 + x.2.2,x.2.1)

def slope (j : Fin 4) (x : Bits) : Bits :=
  if j = 0 then 0 else if j = 1 then x else if j = 2 then shift x else x + shift x

def toggle (x : Bits) : Bits := (x.1 + 1,x.2)

/-- The only finite comparison of slopes is on four maps of eight elements. -/
theorem slope_inj : ∀ j k, j ≠ k → ∀ x y, slope j x - slope k x = slope j y - slope k y →
    x = y := by decide +kernel

theorem toggle_twice : ∀ x, toggle (toggle x) = x := by decide
theorem toggle_ne : ∀ x, toggle x ≠ x := by decide
theorem last_bit : ∀ j x, (slope j (toggle x)).2.2 = (slope j x).2.2 := by decide

def bits : Fin 8 ≃ Bits :=
  (Fintype.equivFinOfCardEq (show Fintype.card Bits = 8 by simp [Bits,ZMod.card])).symm

def array : Table 4 8 := fun j z => bits.symm (bits z.2 + slope j (bits z.1))

lemma label (j : Fin 4) (z : Cell 8) :
    bits (array j z) = bits z.2 + slope j (bits z.1) :=
  bits.apply_symm_apply _

theorem oa : IsOA array := by
  intro j k ne
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro z w eq
  obtain ⟨hj,hk⟩ := Prod.mk.inj eq
  have eqj := congrArg bits hj
  have eqk := congrArg bits hk
  rw [label,label] at eqj eqk
  have same := congrArg₂ (· - ·) eqj eqk
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at same
  have x := slope_inj j k ne _ _ same
  rw [x] at eqj
  exact Prod.ext (bits.injective x) (bits.injective (add_right_cancel eqj))

theorem latin : Transversals array Prod.fst := by
  intro l
  obtain ⟨j,b⟩ := l
  constructor
  · intro z w hz
    have eq := congrArg bits (z.property.trans w.property.symm)
    change bits (array j z.val) = bits (array j w.val) at eq
    change z.val.1 = w.val.1 at hz
    rw [label,label,hz] at eq
    exact Subtype.ext (Prod.ext hz (bits.injective (add_right_cancel eq)))
  · intro i
    let y := bits.symm (bits b - slope j (bits i))
    have valid : array j (i,y) = b := by
      apply bits.injective
      rw [label]
      simp [y]
    exact ⟨⟨(i,y),valid⟩,rfl⟩

def mate (i : Fin 8) : Fin 8 := bits.symm (toggle (bits i))

def flag (z : Cell 8) : Bool := decide ((bits z.2).2.2 = 1)

lemma mate_ne (i) : mate i ≠ i := by
  intro eq
  exact toggle_ne _ ((bits.apply_symm_apply (toggle (bits i))).symm.trans (congrArg bits eq))

theorem plan : IsPlan array Prod.fst mate flag := by
  refine ⟨latin,?_,?_,?_,?_⟩
  · intro i
    simp [mate,toggle_twice]
  · intro i
    exact ⟨(i,bits.symm 0),rfl,by simp [flag]⟩
  · intro i
    exact ⟨fun _ => ⟨(i,bits.symm (0,0,1)),rfl,by simp [flag]⟩,fun _ => mate_ne i⟩
  · rintro z w ⟨_,j,hj⟩ eq
    have first : bits w.1 = toggle (bits z.1) :=
      (congrArg bits eq.symm).trans (bits.apply_symm_apply _)
    have he := congrArg bits hj
    rw [label,label,first] at he
    have last := congrArg (fun x : Bits => x.2.2) he
    change (bits z.2).2.2 + (slope j (bits z.1)).2.2 =
      (bits w.2).2.2 + (slope j (toggle (bits z.1))).2.2 at last
    rw [last_bit] at last
    simp only [flag,add_right_cancel last]

theorem four : HasMatching array 4 := by
  have all : moved mate = univ := eq_univ_of_forall (fun i => mem_moved.mpr (mate_ne i))
  have count := moved_card plan.paired
  rw [all,card_univ,Fintype.card_fin] at count
  exact ⟨_,_,plan.pairing,by omega⟩

/-- All five counts, on the very same array. This is a lower bound,
independent of the pruning or species hypotheses. -/
theorem completion (j : ℕ) (le : j ≤ 4) : ∃ s, Completion array s ∧ rayCount s = 8 + 2*j := by
  obtain ⟨L,m,pair,size⟩ := four
  exact HasMatching.realize (A := array) ⟨L,m,pair,le.trans size⟩ (0,0)

theorem family (i : Fin 3) (j : ℕ) (le : j ≤ 4) :
    ∃ v : Family 3 8, IsFamily v ∧ (∀ k, k ≠ i → IsClassical (v k)) ∧
      rayCount (v i) = 8 + 2*j := by
  obtain ⟨s,h,eq⟩ := completion j le
  exact (family_spectrum _ _ _).mpr ⟨array,s,oa,h,eq⟩

end Eight.Example

namespace Eight

/-- Only the upper inclusion needs a sparsity certificate for all arrays. -/
theorem spectrum_of_sparse (sp : ∀ (A : Table 4 8), IsOA A → ∀ s, Completion A s → Sparse A s)
    (i : Fin 3) (q : ℕ) :
    (∃ v : Family 3 8, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧ rayCount (v i) = q) ↔
      (q = 8 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 16) := by
  constructor
  · intro valid
    obtain ⟨A,s,oa,h,rfl⟩ := (family_spectrum _ _ _).mp valid
    obtain ⟨_,_,_,_,_,_,eq,le⟩ :=
      sparse_structure oa (by decide) h (sp A oa s h) (0,0)
    omega
  · intro choice
    rw [show q = 8 + 2*((q-8)/2) by omega]
    exact Example.family i _ (by omega)

theorem Evidence.all_counts {k : ℕ} {R : Fin k → Table 4 8} (data : Evidence R)
    (i : Fin 3) (q : ℕ) :
    (∃ v : Family 3 8, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧ rayCount (v i) = q) ↔
      (q = 8 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 16) :=
  spectrum_of_sparse (fun _ oa _ h => data.sparse oa h) i q

/-- A nonempty selection indeed gives a nonclassical output in the
original Hilbert-space semantics, with two classical companions. -/
theorem attainable (i : Fin 3) (j : ℕ) (pos : 0 < j) (le : j ≤ 4) :
    ∃ v : Family 3 8, IsFamily v ∧ (∀ k, k ≠ i → IsClassical (v k)) ∧
      IsNonclassical (v i) ∧ rayCount (v i) = 8 + 2*j := by
  obtain ⟨v,h,other,count⟩ := Example.family i j le
  refine ⟨v,h,other,?_,count⟩
  by_contra hn
  have hb := (based_iff_classical (h.square i)).mpr ((classical_iff (h.square i)).mpr hn)
  have bound := hb.count_le
  omega

end Eight

end Nonclassical.Incidence
