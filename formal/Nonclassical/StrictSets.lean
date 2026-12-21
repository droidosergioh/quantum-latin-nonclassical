module

public import Nonclassical.AnalyticSeven

/-! # Ray cardinality and arbitrary sets of pairwise orthogonal squares -/

@[expose] public section
noncomputable section

namespace Nonclassical
open scoped ENat
variable {n t : ℕ} {S : Set (Square n)} {s : Square n} {v : Family t n}

lemma row_subset_rays (s : Square n) (r : Fin n) :
    rowRays s r ⊆ Set.range (fun z => ray (s z)) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨(r,a),rfl⟩

lemma IsSquare.count_row (hs : IsSquare s) (r : Fin n) : (rowRays s r).ncard = n := by
  rw [rowRays,Set.ncard_range_of_injective (hs.row_ray_injective r),
    Nat.card_eq_fintype_card,Fintype.card_fin]

/-- Equivalence with the definition by total number of distinct rays.
This includes the empty square. -/
theorem IsSquare.classical_count (hs : IsSquare s) :
    IsClassical s ↔ (Set.range (fun z => ray (s z))).ncard = n := by
  rw [classical_iff hs]
  constructor
  · intro hn
    by_cases hn' : 0 < n
    · let r : Fin n := ⟨0,hn'⟩
      have eq : Set.range (fun z => ray (s z)) = rowRays s r := by
        apply Set.Subset.antisymm _ (row_subset_rays s r)
        rintro _ ⟨z,rfl⟩
        have rows : rowRays s z.1 = rowRays s r := by_contra (fun he => hn ⟨_,_,he⟩)
        rw [← rows]
        exact ⟨z.2,rfl⟩
      rw [eq,hs.count_row]
    · obtain rfl : n = 0 := by omega
      simp [Cell]
  · rintro cnt ⟨r,p,ne⟩
    have same (a) : rowRays s a = Set.range (fun z => ray (s z)) :=
      Set.eq_of_subset_of_ncard_le (row_subset_rays s a) (by rw [cnt,hs.count_row])
    exact ne ((same r).trans (same p).symm)

theorem IsSquare.nonclassical_count (hs : IsSquare s) :
    IsNonclassical s ↔ n < (Set.range (fun z => ray (s z))).ncard := by
  constructor
  · intro nc
    obtain ⟨r,_,_⟩ := id nc
    have lower := Set.ncard_le_ncard (row_subset_rays s r)
    rw [hs.count_row] at lower
    exact lt_of_le_of_ne lower (fun e => (classical_iff hs).mp (hs.classical_count.mpr e.symm) nc)
  · intro large
    by_contra no
    exact large.ne' (hs.classical_count.mp ((classical_iff hs).mpr no))

/-- A nonclassical member automatically makes an arbitrary such set
finite. Take a finite subset retaining that member and apply the gap. -/
theorem finite_of_nonclassical (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (nc : ∃ a ∈ S, IsNonclassical a) : S.Finite := by
  obtain ⟨a,ha,non⟩ := nc
  by_contra inf
  have large : (↑(n+1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Set.Infinite.encard_eq inf]
    exact le_top
  obtain ⟨T,mem,sub,count⟩ := Set.exists_superset_subset_encard_eq
    (Set.singleton_subset_iff.mpr ha) (by rw [Set.encard_singleton]; exact_mod_cast Nat.succ_pos n)
    large
  have card : T.ncard = n+1 := by rw [Set.ncard_def,count,ENat.toNat_natCast]
  have gap := (upper_set (Nat.succ_pos n) card (fun b hb => hs b (sub hb)) (hp.mono sub)
    ⟨a,mem (Set.mem_singleton _),non⟩).1
  omega

theorem strict_cardinality (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal)
    (nc : ∃ a ∈ S, n < (Set.range (fun z => ray (a z))).ncard) :
    let b := n-S.ncard
    let q := b.sqrt
    S.Finite ∧ S.ncard+2 < n ∧
      (S.ncard : ℝ) / (b - (2 : ℝ)) ≤ max (q : ℝ) (((b : ℝ)-1)/q - 1) ∧
      S.ncard^2 < b*(b-2)^2 := by
  obtain ⟨a,ha,large⟩ := nc
  have non : ∃ b ∈ S, IsNonclassical b :=
    ⟨a,ha,(hs a ha).nonclassical_count.mpr large⟩
  have fin := finite_of_nonclassical hs hp non
  exact ⟨fin,t_strict_set rfl hs hp non ((Set.ncard_pos fin).mpr ⟨a,ha⟩)⟩

theorem four_deficit_encard (hn : 7 ≤ n) (le : ↑(n-4 : ℕ) ≤ S.encard)
    (hs : ∀ a ∈ S, IsSquare a) (hp : S.Pairwise IsOrthogonal) :
    ∀ a ∈ S, IsClassical a := by
  intro a ha
  apply (classical_iff (hs a ha)).mpr
  intro nc
  have fin := finite_of_nonclassical hs hp ⟨a,ha,nc⟩
  rw [← fin.cast_ncard_eq] at le
  exact (classical_iff (hs a ha)).mp (four_deficit_set hn (by exact_mod_cast le) hs hp a ha) nc

theorem seven_encard {T : Set (Square 7)} (hs : ∀ a ∈ T, IsSquare a)
    (hp : T.Pairwise IsOrthogonal) (nc : ∃ a ∈ T, IsNonclassical a) : T.encard ≤ 2 := by
  rw [← (finite_of_nonclassical hs hp nc).cast_ncard_eq]
  exact_mod_cast seven_set hs hp nc

end Nonclassical
