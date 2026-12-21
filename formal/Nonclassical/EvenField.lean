module

public import Nonclassical.FieldLines
public import Nonclassical.SwitchCatalogue

/-!
# Even prime powers

Translation by one exchanges the two values of a character nontrivial at
one. Its kernel supplies the slopes. The verified matching construction
then realizes all the ray counts simultaneously on one orthogonal array.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence.FieldLines
open Finset
variable {K : Type} [Field K] [Fintype K] {n d : ℕ}

omit [Fintype K] in
lemma twice (h : ringChar K = 2) (x : K) : x + x = 0 := by
  have z := CharP.cast_eq_zero K (ringChar K)
  rw [h] at z
  rw [← two_mul,show (2 : K) = 0 by simpa using z,zero_mul]

omit [Fintype K] in
lemma sign_values (h : ringChar K = 2) (ψ : AddChar K ℂ) (x : K) :
    ψ x = 1 ∨ ψ x = -1 := by
  apply sq_eq_one_iff.mp
  rw [pow_two,← ψ.map_add_eq_mul,twice h,ψ.map_zero_eq_one]

lemma half (h : ringChar K = 2) (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1) :
    (univ.filter (fun x => ψ x = 1)).card = Fintype.card K / 2 := by
  have minus := (sign_values h ψ 1).resolve_left nontriv
  have swap (x : K) : ψ (x + 1) = 1 ↔ ¬ψ x = 1 := by
    rw [ψ.map_add_eq_mul,minus]
    rcases sign_values h ψ x with e|e <;> rw [e] <;> norm_num
  have same : (univ.filter (fun x => ψ x ≠ 1)).card =
      (univ.filter (fun x => ψ x = 1)).card := by
    apply card_bij (fun x _ => x + 1)
    · intro x hx
      simp only [mem_filter,mem_univ,true_and] at hx ⊢
      exact (swap x).mpr hx
    · exact fun _ _ _ _ he => add_right_cancel he
    · intro y hy
      refine ⟨y-1,?_,sub_add_cancel _ _⟩
      simp only [mem_filter,mem_univ,true_and] at hy ⊢
      exact (swap _).mp (by rwa [sub_add_cancel])
  have total := card_filter_add_card_filter_not (s := univ) (fun x => ψ x = 1)
  rw [card_univ] at total
  change _ + (univ.filter (fun x => ψ x ≠ 1)).card = _ at total
  omega

def mate (e : Fin n ≃ K) (i : Fin n) : Fin n := e.symm (e i + 1)
def bit (e : Fin n ≃ K) (ψ : AddChar K ℂ) (z : Cell n) : Bool := decide (ψ (e z.2) ≠ 1)

omit [Fintype K] in
lemma mate_free (e : Fin n ≃ K) (i : Fin n) : mate e i ≠ i := by
  intro hi
  have := congrArg e hi
  simp [mate] at this

omit [Fintype K] in
theorem plan (h : ringChar K = 2) (e : Fin n ≃ K)
    (ψ : AddChar K ℂ) (nontriv : ψ 1 ≠ 1) (m : Fin d → K) (good : ∀ i, ψ (m i) = 1) :
    IsPlan (lines e m) Prod.fst (mate e) (bit e ψ) := by
  refine ⟨transversals e m,?_,?_,?_,?_⟩
  · intro i
    simp [mate,add_assoc,twice h]
  · intro i
    exact ⟨(i,e.symm 0),rfl,by simp [bit]⟩
  · intro i
    exact ⟨fun _ => ⟨(i,e.symm 1),rfl,by simp [bit,nontriv]⟩,fun _ => mate_free e i⟩
  · rintro z w ⟨_,i,hi⟩ he
    have first : e w.1 = e z.1 + 1 :=
      (congrArg e he.symm).trans (e.apply_symm_apply _)
    have eq := congrArg e hi
    rw [read,read,first] at eq
    have sec : e w.2 = e z.2 + m i := by linear_combination -eq
    simp [bit,sec,ψ.map_add_eq_mul,good]

theorem even_array (h : ringChar K = 2) (size : Fintype.card K = n) :
    ∃ A : Table (n/2) n, IsOA A ∧ HasMatching A (n/2) := by
  let e := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := K))
  obtain ⟨m,hm,good⟩ := slope_list _ ((half h ψ hψ).trans (congrArg (· / 2) size))
  have p := plan h e ψ hψ m (fun j => (mem_filter.mp (good j)).2)
  have every : moved (mate e) = univ :=
    eq_univ_of_forall (fun i => mem_moved.mpr (mate_free e i))
  have count := moved_card p.paired
  rw [every,card_univ,Fintype.card_fin] at count
  exact ⟨_,oa e hm,_,_,p.pairing,by omega⟩

theorem even_completion (h : ringChar K = 2) (size : Fintype.card K = n)
    (j : ℕ) (le : j ≤ n/2) :
    ∃ (A : Table (n/2) n) (s : Square n), IsOA A ∧ Completion A s ∧ rayCount s = n + 2*j := by
  obtain ⟨A,u,L,m,p,b⟩ := even_array h size
  have two : 1 < n := size ▸ Fintype.one_lt_card
  obtain ⟨s,v,c⟩ := HasMatching.realize (A := A) (j := j)
    ⟨L,m,p,le.trans b⟩ (⟨0,by omega⟩,⟨0,by omega⟩)
  exact ⟨A,s,u,v,c⟩

end Nonclassical.Incidence.FieldLines
