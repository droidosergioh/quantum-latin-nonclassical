module

public import Nonclassical.RankReduction
public import Nonclassical.IncidenceSize

/-!
# From a completion back to Hilbert-space squares

Choose two of the coordinates for a grid. The other coordinates become
ordinary Latin squares in the standard basis. The last output is the
completion in the new point order.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
open scoped TensorProduct
variable {n t : ℕ} {s : Square n} {A : Table (t+1) n}

lemma based_permute (q : Equiv.Perm (Cell n)) :
    Based (s ∘ q) ↔ Based s := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun z => ?_⟩
    obtain ⟨w,rfl⟩ := q.surjective z
    exact hb w
  · rintro ⟨b,hb⟩
    exact ⟨b,fun z => hb _⟩

private lemma basis_of_orthogonal (f : Fin n → Space n) (unit : ∀ a, ‖f a‖ = 1)
    (orth : ∀ a b, a ≠ b → inner ℂ (f a) (f b) = 0) : IsBasis f := by
  have on : Orthonormal ℂ f := ⟨unit,fun a b ne => orth a b ne⟩
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Space])
  exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

/-- Unit entries with the three pointwise orthogonality conditions
give full bases by the Hilbert-space dimensions. -/
theorem family_of_incompatible (w : Family t n)
    (unit : ∀ i z, ‖w i z‖ = 1)
    (row : ∀ i x y, x ≠ y → x.1 = y.1 → inner ℂ (w i x) (w i y) = 0)
    (col : ∀ i x y, x ≠ y → x.2 = y.2 → inner ℂ (w i x) (w i y) = 0)
    (exclusive : ∀ i j, i ≠ j → ∀ x y, x ≠ y →
      inner ℂ (w i x) (w i y) ≠ 0 → inner ℂ (w j x) (w j y) ≠ 0 → False) :
    IsFamily w := by
  constructor
  · intro i
    exact ⟨fun r => basis_of_orthogonal _ (fun _ => unit i _) (fun a b ne =>
      row i (r,a) (r,b) (fun he => ne (congrArg Prod.snd he)) rfl),
      fun c => basis_of_orthogonal _ (fun _ => unit i _) (fun a b ne =>
      col i (a,c) (b,c) (fun he => ne (congrArg Prod.fst he)) rfl)⟩
  · intro i j ne
    have on : Orthonormal ℂ (fun x => w i x ⊗ₜ[ℂ] w j x) := by
      refine ⟨fun x => by rw [TensorProduct.norm_tmul,unit,unit,one_mul],?_⟩
      intro x y diff
      rw [TensorProduct.inner_tmul]
      by_contra hn
      exact exclusive i j ne x y diff (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    have full := on.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Module.finrank_tensorProduct]; simp [Cell,Space])
    exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

/-- In particular, a completion with no common basis cannot become
classical by choosing a new grid or forgetting cell phases. -/
theorem Completion.to_family (h : Completion A s) (oa : IsOA A) (i : Fin t) :
    ∃ (v : Family t n) (q : Equiv.Perm (Cell n)),
      IsFamily v ∧ v i = s ∘ q ∧ (∀ j, j ≠ i → IsClassical (v j)) := by
  let r : Coord t := .inr true
  let c : Coord t := .inr false
  let idx (j : Coord t) : Fin (t+1) :=
    if hj : j ≠ .inl i then (outsideIndex i).symm ⟨j,mem_competitors.mpr hj⟩ else 0
  have diff {j k : Coord t} (hj : j ≠ .inl i) (hk : k ≠ .inl i) (ne : j ≠ k) :
      idx j ≠ idx k := by
    simp only [idx,dite_eq_left hj,dite_eq_left hk]
    exact fun eq => ne (congrArg Subtype.val ((outsideIndex i).symm.injective eq))
  have hr : r ≠ .inl i := by simp [r]
  have hc : c ≠ .inl i := by simp [c]
  let q := (Equiv.ofBijective _ (oa (idx r) (idx c)
    (diff hr hc (by simp [r,c])))).symm
  have projections (x : Cell n) : (A (idx r) (q x),A (idx c) (q x)) = x :=
    q.symm_apply_apply x
  let L (j : Coord t) (x : Cell n) := A (idx j) (q x)
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Family t n := fun j x => if j = i then s (q x) else b (L (.inl j) x)
  have last : v i = s ∘ q := by funext x; simp [v]
  have usual (j : Fin t) (ne : j ≠ i) (x : Cell n) : v j x = b (L (.inl j) x) := by
    simp [v,ne]
  have unit (j : Fin t) (z : Cell n) : ‖v j z‖ = 1 := by
    by_cases ne : j = i
    · rw [ne,last]; exact h.unit _
    · rw [usual j ne]; exact b.orthonormal.norm_eq_one _
  have hit {j : Fin t} {x y : Cell n} (ne : j ≠ i)
      (hn : inner ℂ (v j x) (v j y) ≠ 0) : L (.inl j) x = L (.inl j) y := by
    rw [usual j ne,usual j ne] at hn
    by_contra different
    exact hn (b.orthonormal.inner_eq_zero different)
  have vanish (j : Fin t) {k : Coord t} (hk : k ≠ .inl i) (ne : .inl j ≠ k)
      {x y : Cell n} (xy : x ≠ y) (eq : L k x = L k y) :
      inner ℂ (v j x) (v j y) = 0 := by
    have dxy : q x ≠ q y := fun he => xy (q.injective he)
    by_cases hj : j = i
    · rw [hj,last]
      exact h.orthogonal ⟨dxy,idx k,eq⟩
    · by_contra hn
      exact dxy (oa.eq_of_two (diff (by simp [hj]) hk ne) (hit hj hn) eq)
  have family : IsFamily v := by
    apply family_of_incompatible v unit
    · intro j x y xy eq
      apply vanish j hr (by simp [r]) xy
      exact (congrArg Prod.fst (projections x)).trans
        (eq.trans (congrArg Prod.fst (projections y)).symm)
    · intro j x y xy eq
      apply vanish j hc (by simp [c]) xy
      exact (congrArg Prod.snd (projections x)).trans
        (eq.trans (congrArg Prod.snd (projections y)).symm)
    · intro j k jk x y xy hj hk
      by_cases ji : j = i
      · have ki : k ≠ i := fun e => jk (ji.trans e.symm)
        exact hj (vanish j (k := .inl k) (by simp [ki]) (by simp [jk]) xy (hit ki hk))
      · exact hk (vanish k (k := .inl j) (by simp [ji]) (by simp [jk.symm]) xy (hit ji hj))
  refine ⟨v,q,family,last,fun j ne => (based_iff_classical (family.square j)).mp ?_⟩
  exact ⟨b,fun z => ⟨L (.inl j) z,congrArg ray (usual j ne z)⟩⟩

/-- The completion problem is equivalent to adjoining one nonclassical
output to t-1 classical outputs. No restriction to small orders is needed. -/
theorem completion_iff_family (n : ℕ) (i : Fin t) :
    (∃ (A : Table (t+1) n) (s : Square n), IsOA A ∧ Completion A s ∧ ¬ Based s) ↔
    ∃ v : Family t n, IsFamily v ∧ (∀ j, j ≠ i → IsClassical (v j)) ∧
      IsNonclassical (v i) := by
  constructor
  · rintro ⟨A,s,oa,h,nb⟩
    obtain ⟨v,q,hv,he,other⟩ := h.to_family oa i
    refine ⟨v,hv,other,?_⟩
    by_contra hn
    have e := (based_iff_classical (hv.square i)).mpr ((classical_iff (hv.square i)).mpr hn)
    rw [he,based_permute] at e
    exact nb e
  · rintro ⟨v,h,other,nc⟩
    obtain ⟨A,oa,hc⟩ := h.array_of_others other
    exact ⟨A,v i,oa,hc,fun hb =>
      (classical_iff (h.square i)).mp ((based_iff_classical (h.square i)).mp hb) nc⟩

end Nonclassical.Incidence
