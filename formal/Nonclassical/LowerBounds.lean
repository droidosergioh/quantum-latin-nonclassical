module

public import Nonclassical.EvenField
public import Nonclassical.OddField
public import Nonclassical.EightMaximum
public import Nonclassical.AnalyticSeven
public import Nonclassical.CatalogueReduction

/-!
# Prime-power families and the small maxima

The field constructions and the maximum at seven are unconditional.
The maximum at nine has the same explicit catalogue hypotheses as
the upper bound. Its lower bound is unconditional.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Incidence Incidence.FieldLines
variable {n : ℕ}

theorem prime_power_completion (hp : IsPrimePow n) (j : ℕ) (le : j ≤ n/2) :
    ∃ (A : Table (n/2) n) (s : Square n), IsOA A ∧ Completion A s ∧
      rayCount s = if n % 2 = 0 then n + 2*j else n^2 := by
  classical
  obtain ⟨p,k,prime,pos,size⟩ := (isPrimePow_nat_iff n).mp hp
  let : Fact p.Prime := ⟨prime⟩
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = n := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k pos.ne').trans size
  have even : ringChar K = 2 ↔ n % 2 = 0 := by
    rw [FiniteField.even_card_iff_char_two,card]
  by_cases parity : n % 2 = 0
  · simpa only [parity,ite_true] using even_completion (even.mpr parity) card j le
  · simpa only [parity,ite_false] using odd_completion (mt even.mp parity) card

/-- Proposition on lower bounds, including the number of rays and all classical mates. -/
theorem p_lower (hp : IsPrimePow n) (large : 4 ≤ n) (i : Fin (n/2-1))
    (j : ℕ) (pos : 0 < j) (le : j ≤ n/2) :
    ∃ v : Family (n/2-1) n, IsFamily v ∧ (∀ k, k ≠ i → IsClassical (v k)) ∧
      IsNonclassical (v i) ∧ rayCount (v i) = if n % 2 = 0 then n + 2*j else n^2 := by
  have build : ∃ v : Family (n/2-1) n, IsFamily v ∧ (∀ k, k ≠ i → IsClassical (v k)) ∧
      rayCount (v i) = if n % 2 = 0 then n + 2*j else n^2 := by
    apply (family_spectrum _ _ _).mpr
    rw [show n/2 - 1 + 1 = n/2 by omega]
    exact prime_power_completion hp j le
  obtain ⟨v,h,other,count⟩ := build
  refine ⟨v,h,other,?_,count⟩
  by_contra hn
  have hb := (based_iff_classical (h.square i)).mpr ((classical_iff (h.square i)).mpr hn)
  have bound := hb.count_le
  have big : n < n^2 := by nlinarith
  split at count <;> omega

theorem prime_power_lower (hp : IsPrimePow n) (large : 4 ≤ n) :
    n/2-1 ∈ nonclassicalSizes n := by
  let i : Fin (n/2-1) := ⟨0,by omega⟩
  obtain ⟨v,h,_,nc,_⟩ := p_lower hp large i 1 (by decide) (by omega)
  exact ⟨v,h,i,nc⟩

theorem seven_maximum : IsGreatest (nonclassicalSizes 7) 2 := by
  have power : IsPrimePow 7 := (isPrimePow_nat_iff _).mpr ⟨7,1,by decide,by decide,rfl⟩
  refine ⟨prime_power_lower power (by decide),?_⟩
  rintro t ⟨v,h,nc⟩
  exact seven_upper h nc

theorem nine_lower : 3 ∈ nonclassicalSizes 9 := by
  have power : IsPrimePow 9 := (isPrimePow_nat_iff _).mpr ⟨3,2,by decide,by decide,rfl⟩
  exact prime_power_lower power (by decide)

theorem nine_maximum_of_catalogue (R : Fin 371 → Table 5 9)
    (bound : Nat.card (Species 5 9) ≤ 371) (legal : ∀ i, IsOA (R i))
    (different : Function.Injective (fun i => signature (R i)))
    (tests : ∀ i, OnLine (R i) (0,0) (FullRank (ZMod 5) (R i))) :
    IsGreatest (nonclassicalSizes 9) 3 := by
  refine ⟨nine_lower,?_⟩
  rintro t ⟨v,h,i,nc⟩
  by_contra! big
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have labels := catalogue_reduction (t := 4) (p := 5) (by decide)
    (by omega) h R (0,0) bound legal different tests
  exact (classical_iff (h.square i)).mp (h.classical_labels_iff.mp labels i) nc

end Nonclassical
