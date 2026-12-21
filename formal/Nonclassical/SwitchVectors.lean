module

public import Nonclassical.SwitchPlan

/-!
# Realizing a finite switch plan

For each matched pair of labels use the symmetric unitary matrix with
diagonal (1+i)/2 and off-diagonal (1-i)/2. This removes any need to
orient the pair. Flags select the original or the new basis at each cell.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
open scoped ComplexConjugate
variable {d n : ℕ} {A : Table d n} {L : Symbols n} {m : Fin n → Fin n} {b : Cell n → Bool}

namespace Change

def c : ℂ := (1 + Complex.I) / 2

lemma c_ne : c ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro e
  have he := congrArg Complex.re e
  simp at he

lemma norm_c : conj c * c + c * conj c = 1 := by
  simp only [c,map_div₀,map_add,map_one,map_ofNat,Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma cross_c : conj c * conj c + c * c = 0 := by
  simp only [c,map_div₀,map_add,map_one,map_ofNat,Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A new basis on all paired planes, leaving the axes fixed. -/
def turn (B : Basis n) (m : Fin n → Fin n) (i : Fin n) : Space n :=
  c • B i + conj c • B (m i)

lemma expansion (B : Basis n) (m : Fin n → Fin n) (i j : Fin n) :
    inner ℂ (B i) (turn B m j) =
    c * (if i = j then 1 else 0) + conj c * (if i = m j then 1 else 0) := by
  simp only [turn,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp B.orthonormal]

lemma orthonormal (B : Basis n) (hm : Function.Involutive m) :
    Orthonormal ℂ (turn B m) := by
  rw [orthonormal_iff_ite]
  intro i j
  have e : inner ℂ (turn B m i) (turn B m j) =
      conj c * inner ℂ (B i) (turn B m j) + c * inner ℂ (B (m i)) (turn B m j) := by
    rw [turn,inner_add_left,inner_smul_left,inner_smul_left]
    simp
  rw [e,expansion,expansion,if_congr hm.eq_iff rfl rfl,
    if_congr hm.injective.eq_iff rfl rfl]
  calc
    _ = (conj c * c + c * conj c) * (if i = j then 1 else 0) +
        (conj c * conj c + c * c) * (if i = m j then 1 else 0) := by ring
    _ = _ := by rw [norm_c,cross_c,one_mul,zero_mul,add_zero]

lemma new_ray (B : Basis n) {i j : Fin n} (moved : m j ≠ j) :
    ray (B i) ≠ ray (turn B m j) := by
  intro eq
  obtain ⟨a,_,he⟩ := (ray_eq_iff _ _).mp eq
  have support (k : Fin n) (hk : inner ℂ (B k) (turn B m j) ≠ 0) : k = i := by
    by_contra ne
    rw [he,inner_smul_right,B.orthonormal.inner_eq_zero ne,mul_zero] at hk
    exact hk rfl
  have first := support j (by simpa [expansion,moved.symm] using c_ne)
  have second := support (m j) (by simpa [expansion,moved] using c_ne)
  exact moved (second.trans first.symm)

lemma ray_iff {v : Fin n → Space n} (on : Orthonormal ℂ v) (i j : Fin n) :
    ray (v i) = ray (v j) ↔ i = j := by
  constructor
  · intro eq
    obtain ⟨a,ne,he⟩ := (ray_eq_iff _ _).mp eq
    by_contra diff
    have e := on.inner_eq_zero diff
    rw [he,inner_smul_right,orthonormal_iff_ite.mp on,ite_eq_left rfl,mul_one] at e
    exact ne e
  · rintro rfl
    rfl

end Change

/-- The basis at cells with a false flag remains unchanged. -/
def switched (B : Basis n) (L : Symbols n) (m : Fin n → Fin n) (b : Cell n → Bool) :
    Square n :=
  fun z => if b z then Change.turn B m (L z) else B (L z)

namespace IsPlan
variable (plan : IsPlan A L m b)
include plan

lemma switched_unit (B : Basis n) (z : Cell n) : ‖switched B L m b z‖ = 1 := by
  unfold switched
  split
  · exact (Change.orthonormal B plan.paired).norm_eq_one _
  · exact B.orthonormal.norm_eq_one _

lemma switched_orthogonal (B : Basis n) {z w : Cell n} (c : Collinear A z w) :
    inner ℂ (switched B L m b z) (switched B L m b w) = 0 := by
  have ne := plan.distinct c
  have apart (h : b z ≠ b w) : m (L z) ≠ L w := fun eq => h (plan.cut z w c eq)
  cases hz : b z <;> cases hw : b w
  · simpa [switched,hz,hw] using B.orthonormal.inner_eq_zero ne
  · have far : L z ≠ m (L w) := mt plan.paired.eq_iff.mpr (apart (by simp [hz,hw]))
    simp [switched,hz,hw,Change.expansion,ne,far]
  · have far := (apart (by simp [hz,hw])).symm
    rw [inner_eq_zero_symm]
    simp [switched,hz,hw,Change.expansion,ne.symm,far]
  · simpa [switched,hz,hw] using (Change.orthonormal B plan.paired).inner_eq_zero ne

theorem switched_completion (B : Basis n) : Completion A (switched B L m b) := by
  refine ⟨plan.switched_unit B,fun l => ?_⟩
  have on : Orthonormal ℂ (fun z : Fiber A l => switched B L m b z.val) := by
    refine ⟨fun z => plan.switched_unit B z.val,?_⟩
    intro z w ne
    exact plan.switched_orthogonal B
      ⟨mt Subtype.ext ne,l.1,z.property.trans w.property.symm⟩
  have size := Fintype.card_congr (Equiv.ofBijective _ (plan.latin l))
  have full := on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa [Space] using size)
  exact ⟨OrthonormalBasis.mk on full.ge,OrthonormalBasis.coe_mk on full.ge⟩

theorem switched_encodes (B : Basis n) : Encodes (switched B L m b) L b := by
  intro z w
  cases hz : b z <;> cases hw : b w
  · simpa [switched,hz,hw] using Change.ray_iff B.orthonormal (L z) (L w)
  · simp [switched,hz,hw,Change.new_ray B (plan.flag hw)]
  · simp [switched,hz,hw,(Change.new_ray B (i := L w) (plan.flag hz)).symm]
  · simpa [switched,hz,hw] using
      Change.ray_iff (Change.orthonormal B plan.paired) (L z) (L w)

/-- Every eligible simultaneous choice gives a genuine completion with
exactly two extra rays per selected pair. -/
theorem realize (B : Basis n) : Completion A (switched B L m b) ∧
    rayCount (switched B L m b) = n + 2 * (starts m).card :=
  ⟨plan.switched_completion B,plan.ray_count (plan.switched_encodes B)⟩

end IsPlan

end Nonclassical.Incidence
