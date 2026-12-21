module

public import Nonclassical.SwitchCriterion

/-!
# Two simultaneous bases for the actual completion

For all switched pairs at once choose a reference basis and a second
orthonormal basis. The support of their transition matrix is precisely
the matching plus the diagonal. The entrywise formula preserves phases.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {l : Line d n}
    {L : Symbols n} {m : Fin n → Fin n} {b : Cell n → Bool}

def TwoBases (s : Square n) (L : Symbols n) (m : Fin n → Fin n) (b : Cell n → Bool) : Prop :=
  ∃ (B C : Basis n) (a : Cell n → ℂ),
    (∀ i, m i = i → C i = B i) ∧
    (∀ i j, inner ℂ (B i) (C j) ≠ 0 ↔ i = j ∨ i = m j) ∧
    (∀ z, ‖a z‖ = 1) ∧
    ∀ z, s z = a z • (if b z then C (L z) else B (L z))

private lemma reference_flags (plan : IsPlan A L m b) (h : Completion A s)
    (e : Fin n ≃ Fiber A l)
    (uses : ∀ z, components A s z l =
      if b z then {(e (L z)).val,(e (m (L z))).val} else {(e (L z)).val})
    (i : Fin n) : L (e i).val = i ∧ b (e i).val = false := by
  let z := (e i).val
  have ref : z ∈ line A l := mem_line.mpr (e i).property
  have eq := uses z
  rw [h.reference ref] at eq
  cases flag : b z with
  | false =>
    rw [flag] at eq
    have single : z = (e (L z)).val := singleton_inj.mp eq
    exact ⟨e.injective (Subtype.ext single.symm),rfl⟩
  | true =>
    have diff : (e (L z)).val ≠ (e (m (L z))).val :=
      fun same => plan.flag flag (e.injective (Subtype.ext same.symm))
    rw [flag] at eq
    have card := congrArg Finset.card eq
    simp [diff] at card

private lemma basis_at_reps (h : Completion A s) (plan : IsPlan A L m b) (code : Encodes s L b)
    (e : Fin n ≃ Fiber A l)
    (uses : ∀ z, components A s z l =
      if b z then {(e (L z)).val,(e (m (L z))).val} else {(e (L z)).val})
    (r : Fin n → Cell n) (name : ∀ i, L (r i) = i)
    (flag : ∀ i, b (r i) = true ↔ m i ≠ i) :
    IsBasis (fun i => s (r i)) := by
  have on : Orthonormal ℂ (fun i => s (r i)) := by
    refine ⟨fun i => h.unit _,?_⟩
    intro i j ne
    change inner ℂ (s (r i)) (s (r j)) = 0
    by_cases paired : m i = j
    · have changed : b (r i) = true := (flag i).mpr (paired.trans_ne ne.symm)
      have changed' : b (r j) = true := (flag j).mpr (by rw [← paired,plan.paired i,paired]; exact ne)
      let k := (l.1,A l.1 (r i))
      obtain ⟨w,hw⟩ := (plan.latin k).surjective j
      have label : L w.val = j := hw
      have col : Collinear A (r i) w.val :=
        ⟨fun eq => ne ((name i).symm.trans ((congrArg L eq).trans label)),l.1,w.property.symm⟩
      have same := plan.cut _ _ col (by rw [name,label,paired])
      have eq := (code w.val (r j)).mpr
        ⟨label.trans (name j).symm,same.symm.trans (changed.trans changed'.symm)⟩
      obtain ⟨c,_,he⟩ := (ray_eq_iff _ _).mp eq
      rw [he,inner_smul_right,h.orthogonal col,mul_zero]
    · by_contra hit
      obtain ⟨x,xi,xj⟩ := common_of_hit h (mass_ne.mpr hit) l
      have mem (a) (ha : x ∈ components A s (r a) l) :
          x = (e a).val ∨ x = (e (m a)).val := by
        rw [uses,name] at ha
        split at ha
        · simpa using ha
        · exact Or.inl (mem_singleton.mp ha)
      have inj (a c) (eq : (e a).val = (e c).val) : a = c := e.injective (Subtype.ext eq)
      rcases mem i xi with hi | hi <;> rcases mem j xj with hj | hj
      · exact ne (inj _ _ (hi.symm.trans hj))
      · exact paired (plan.paired.eq_iff.mpr (inj _ _ (hi.symm.trans hj)))
      · exact paired (inj _ _ (hi.symm.trans hj))
      · exact ne (plan.paired.injective (inj _ _ (hi.symm.trans hj)))
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Space])
  exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

theorem Uses.two_bases (uses : Uses A s l L m b) (h : Completion A s)
    (plan : IsPlan A L m b) (code : Encodes s L b) : TwoBases s L m b := by
  obtain ⟨e,expansion⟩ := uses
  have ref := reference_flags plan h e expansion
  have pick (i : Fin n) : ∃ z, L z = i ∧ (b z = true ↔ m i ≠ i) ∧ (m i = i → z = (e i).val) := by
    by_cases eq : m i = i
    · exact ⟨_,(ref i).1,by simp [(ref i).2,eq],fun _ => rfl⟩
    · obtain ⟨z,hz,bz⟩ := (plan.used i).mp eq
      exact ⟨z,hz,by simp [bz,eq],fun same => (eq same).elim⟩
  choose r name flag fixed using pick
  obtain ⟨B₀,hB₀⟩ := h.basis l
  let B := B₀.reindex e.symm
  have hB (i) : B i = s (e i).val := by simp [B,OrthonormalBasis.reindex_apply,hB₀]
  obtain ⟨C,hC⟩ := basis_at_reps h plan code e expansion r name flag
  have hC' (i) : C i = s (r i) := congrFun hC i
  let g (z) := if b z then C (L z) else B (L z)
  have scalar (z) : ∃ a : ℂ, s z = a • g z := by
    have same : ray (g z) = ray (s z) := by
      unfold g
      split
      · rename_i bz
        rw [hC',code]
        exact ⟨name _,((flag _).mpr (plan.flag bz)).trans bz.symm⟩
      · rename_i off
        rw [hB,code]
        exact ⟨(ref _).1,(ref _).2.trans (by cases hz : b z; rfl; exact (off hz).elim)⟩
    obtain ⟨a,_,he⟩ := (ray_eq_iff _ _).mp same
    exact ⟨a,he⟩
  choose a ha using scalar
  refine ⟨B,C,a,?_,?_,?_,ha⟩
  · intro i hi
    rw [hB,hC',fixed i hi]
  · intro i j
    have mem : (e i).val ∈ components A s (r j) l ↔ i = j ∨ i = m j := by
      rw [expansion,name]
      have inj (k) : (e i).val = (e k).val ↔ i = k :=
        ⟨fun eq => e.injective (Subtype.ext eq),fun eq => by rw [eq]⟩
      by_cases eq : m j = j
      · simp [eq,flag,inj]
      · simp [flag,eq,inj]
    rw [mem_components,and_iff_right (mem_line.mpr (e i).property),mass_ne] at mem
    rw [hB,hC']
    exact mem
  · intro z
    have unit : ‖g z‖ = 1 := by
      unfold g
      split
      · exact C.orthonormal.norm_eq_one _
      · exact B.orthonormal.norm_eq_one _
    have hz := h.unit z
    rw [ha z,norm_smul,unit,mul_one] at hz
    exact hz

/-- All actual entries, up to their individual phases, arise by choosing
between two fixed bases that differ precisely on the paired planes. -/
theorem changes_of_basis (oa : IsOA A) (nd : n ≤ 2*d) (h : Completion A s)
    (small : Sparse A s) (l : Line d n) :
    ∃ L m b, IsPlan A L m b ∧ TwoBases s L m b ∧ Encodes s L b ∧
      rayCount s = n + 2 * (starts m).card := by
  obtain ⟨L,m,b,plan,code,uses⟩ := plan_of_sparse oa nd h small l
  exact ⟨L,m,b,plan,uses.two_bases h plan code,code,plan.ray_count code⟩

end Nonclassical.Incidence
