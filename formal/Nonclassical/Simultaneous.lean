module

public import Nonclassical.SingletonCost

/-!
# Simultaneous singleton cells

A comparison at order nine with two singleton outputs uses all the
available columns. In each remaining output the only position used
must be the same ray. This is a local conclusion, valid without any
assumption that a remaining output is classical.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
open Finset
variable {n t : ℕ} {v : Family t n} {i j : Fin t} {s : Square n}

lemma IsSquare.ray_of_one (hs : IsSquare s) {x : Cell n} {r c : Fin n}
    (one : (support s x r).card = 1) (hc : c ∈ support s x r) :
    ray (s x) = ray (s (r,c)) := by
  obtain ⟨d,hd⟩ := card_eq_one.mp one
  rw [hd,mem_singleton] at hc
  subst d
  have m := hs.support_mass x r
  rw [hd,sum_singleton] at m
  exact (mass_one_iff_ray hs.unit _ _).mp m

/-- Two full transversals from distinct outputs intersect exactly once. -/
theorem IsFamily.full_intersection (h : IsFamily v) (ne : i ≠ j) {x y : Cell n}
    (hx : mult (v i) x = n) (hy : mult (v j) y = n) :
    ∃! z, z ∈ occ (v i) x ∧ z ∈ occ (v j) y := by
  have hj : Sum.inl j ∈ competitors i :=
    mem_competitors.mpr (fun e => ne (Sum.inl.inj e.symm))
  have e : ∑ z ∈ occ (v i) x, mass (v j) y z = 1 := h.full_mass hj hx y
  obtain ⟨z,hz,hit⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have he : z ∈ occ (v j) y := by
    apply mem_occ.mpr
    by_contra hn
    exact mass_ne.mp hit (inner_eq_zero_symm.mp ((h.square j).full_orthogonal (Ne.symm hn) hy))
  refine ⟨z,⟨hz,he⟩,?_⟩
  rintro w ⟨hw,gw⟩
  by_contra diff
  exact (h.square j).inner_ne_of_occ gw he
    ((h.pair i j ne).exclusive diff ((h.square i).inner_ne_of_occ hw hz))

/-- The cells of a fixed row whose ray agrees with the one at y. -/
def matching (s : Square n) (y : Cell n) (r : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun c => ray (s (r,c)) = ray (s y))

lemma mem_matching {y : Cell n} {r c : Fin n} :
    c ∈ matching s y r ↔ ray (s (r,c)) = ray (s y) := by
  classical
  simp [matching]

lemma IsSquare.matching_le (hs : IsSquare s) (y : Cell n) (r : Fin n) :
    (matching s y r).card ≤ 1 :=
  card_le_one.mpr (fun _ ha _ hb => hs.row_ray_injective r
    ((mem_matching.mp ha).trans (mem_matching.mp hb).symm))

namespace Nine
variable {v : Family 4 9} {i j : Fin 4} {x y : Cell 9} {r c : Fin 9}

/-- The two remaining outputs, excluding i and j. -/
def rest (i j : Fin 4) := (univ.erase i).erase j

lemma mem_rest {k : Fin 4} : k ∈ rest i j ↔ k ≠ i ∧ k ≠ j := by
  simp [rest,and_comm]

lemma rest_card (ne : i ≠ j) : (rest i j).card = 2 := by
  rw [rest,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

/-- Positions of simultaneous singletons in row r outside y's column
and having a different ray from y in each remaining output. -/
def positions (v : Family 4 9) (i j : Fin 4) (y : Cell 9) (r : Fin 9) : Finset (Fin 9) :=
  (jointCols v i j r).erase y.2 \ (rest i j).biUnion (fun k => matching (v k) y r)

variable (h : IsFamily v)
include h

theorem simultaneous (ne : i ≠ j) (hi : mult (v i) x = 1) (hj : mult (v j) x = 1)
    (hr : r ≠ x.1) :
    (support (v i) x r).card = 3 ∧ (support (v j) x r).card = 3 ∧
    (∀ k ∈ rest i j, (support (v k) x r).card = 1) ∧
    ∀ c, c ≠ x.2 → ∃! k, c ∈ support (v k) x r := by
  have hw := h.row_three (by decide)
  have low := pair_of_singles ne hi hj
  have up := h.singleton_cost (by decide) hw x
  have tight : 4 + (singles v x).card * (3 - 1) = 9 - 1 := by omega
  have eq : ({i,j} : Finset _) = singles v x := by
    refine eq_of_subset_of_card_le
      (insert_subset (mem_singles.mpr hi) (singleton_subset_iff.mpr (mem_singles.mpr hj))) ?_
    rw [card_pair ne]
    omega
  obtain ⟨sizes,cover⟩ := h.tight_packing hw x tight hr
  refine ⟨?_,?_,?_,cover⟩
  · rw [sizes,charge,ite_eq_left (mem_singles.mpr hi)]
  · rw [sizes,charge,ite_eq_left (mem_singles.mpr hj)]
  · intro k hk
    have kn : k ∉ singles v x := by
      obtain ⟨a,b⟩ := mem_rest.mp hk
      rw [← eq]
      simp [a,b]
    rw [sizes,charge,ite_eq_right kn]

/-- On a full j-transversal the positions above must hit y in i.
The expansion of each of these entries on y's row has weight three. -/
theorem positions_hit (ne : i ≠ j) (hy : mult (v j) y = 9) (hr : r ≠ y.1)
    (hc : c ∈ positions v i j y r) :
    (support (v i) (r,c) y.1).card = 3 ∧ y.2 ∈ support (v i) (r,c) y.1 := by
  obtain ⟨inside,avoid⟩ := mem_sdiff.mp hc
  obtain ⟨out,hjoint⟩ := mem_erase.mp inside
  obtain ⟨a,b⟩ := mem_jointCols.mp hjoint
  have hi := (multiplicity_nine h i (r,c)).resolve_right a
  have hj := (multiplicity_nine h j (r,c)).resolve_right b
  obtain ⟨wi,_,others,cover⟩ := simultaneous h ne hi hj (r := y.1) hr.symm
  refine ⟨wi,?_⟩
  obtain ⟨k,hk,_⟩ := cover y.2 out.symm
  by_cases ki : k = i
  · exact ki ▸ hk
  by_cases kj : k = j
  · subst k
    exact False.elim (mass_ne.mpr (mem_support.mp hk)
      ((h.square j).full_zero (by omega : mult (v j) (r,c) < 9) hy))
  have kr := mem_rest.mpr ⟨ki,kj⟩
  have he := (h.square k).ray_of_one (others k kr) hk
  exact False.elim (avoid (mem_biUnion.mpr ⟨k,kr,mem_matching.mpr he⟩))

/-- With at least two full rays one can arrange that y's column
already falls outside the simultaneous singleton positions. -/
lemma second_full (hy : mult (v j) y = 9) (two : 2 ≤ (fullRays (v j)).card) :
    ∃ r : Fin 9, r ≠ y.1 ∧ mult (v j) (r,y.2) = 9 := by
  have hs := h.square j
  have pos : 0 < ((fullCols (v j) y.1).erase y.2).card := by
    rw [card_erase_of_mem (mem_fullCols.mpr hy), ← hs.fullRays_card]
    omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  obtain ⟨diff,full⟩ := mem_erase.mp hc
  have m := mem_fullCols.mp full
  obtain ⟨r,he,_⟩ := (hs.full_transversal m).2 y.2
  refine ⟨r,?_,(mult_eq he).symm.trans m⟩
  rintro rfl
  exact diff (hs.row_ray_injective _ he)

lemma joint_after_column (i : Fin 4) (hj : IsNonclassical (v j)) (hy : mult (v j) y = 9) :
    ∃ r : Fin 9, r ≠ y.1 ∧
      6 ≤ ((jointCols v i j r).erase y.2).card + (fullRays (v i)).card := by
  have cap := full_nine h j hj
  by_cases two : 2 ≤ (fullRays (v j)).card
  · obtain ⟨r,hr,m⟩ := second_full h hy two
    have out : y.2 ∉ jointCols v i j r := fun e => (mem_jointCols.mp e).2 m
    refine ⟨r,hr,?_⟩
    rw [erase_eq_of_notMem out]
    have count := h.joint_card i j r
    omega
  · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (univ.erase y.1).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; decide)
    refine ⟨r,(mem_erase.mp hr).1,?_⟩
    have count := h.joint_card i j r
    by_cases mem : y.2 ∈ jointCols v i j r
    · rw [card_erase_of_mem mem]; omega
    · rw [erase_eq_of_notMem mem]; omega

/-- At least 4 - s_i positions in one other row must use the chosen
column in the transition in i. This covers both repetition cases. -/
theorem positions_many (ne : i ≠ j) (hj : IsNonclassical (v j)) (hy : mult (v j) y = 9) :
    ∃ r : Fin 9, r ≠ y.1 ∧ 4 ≤ (positions v i j y r).card + (fullRays (v i)).card := by
  obtain ⟨r,hr,low⟩ := joint_after_column h i hj hy
  let T := (rest i j).biUnion (fun k => matching (v k) y r)
  have size : T.card ≤ 2 := by
    refine card_biUnion_le.trans ?_
    have le := sum_le_sum (s := rest i j) (fun k _ => (h.square k).matching_le y r)
    simpa only [sum_const,Nat.nsmul_eq_mul, mul_one, rest_card ne] using le
  have e : ((jointCols v i j r).erase y.2).card ≤ (positions v i j y r).card + T.card :=
    card_le_card_sdiff_add_card
  exact ⟨r,hr,by omega⟩

/-- The selected j-cell can also be chosen full in i if i has a full ray. -/
theorem choose_full (ne : i ≠ j) (pos : 0 < (fullRays (v j)).card) :
    ∃ y, mult (v j) y = 9 ∧ (0 < (fullRays (v i)).card → mult (v i) y = 9) := by
  obtain ⟨_,hy⟩ := card_pos.mp pos
  obtain ⟨y,my,_⟩ := mem_fullRays.mp hy
  by_cases hi : 0 < (fullRays (v i)).card
  · obtain ⟨_,hx⟩ := card_pos.mp hi
    obtain ⟨x,mx,_⟩ := mem_fullRays.mp hx
    obtain ⟨z,⟨a,b⟩,_⟩ := h.full_intersection ne mx my
    exact ⟨z, (mult_eq (mem_occ.mp b)).symm.trans my, fun _ =>
      (mult_eq (mem_occ.mp a)).symm.trans mx⟩
  · exact ⟨y,my,fun h => False.elim (hi h)⟩

end Nine
end Nonclassical
