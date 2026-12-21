module

public import Nonclassical.Family

/-!
# Classical squares and classical labels

A square is classical when its entries come from a single orthonormal
basis by a Latin arrangement and multiplication by phases. Each output
may choose its own basis. The labels of two orthogonal classical squares
form a pair of orthogonal ordinary Latin squares.
-/

@[expose] public section
noncomputable section

namespace Nonclassical
variable {n t : ℕ}

abbrev Symbols (n : ℕ) := Cell n → Fin n
abbrev Basis (n : ℕ) := OrthonormalBasis (Fin n) ℂ (Space n)

structure IsLatin (L : Symbols n) : Prop where
  row : ∀ r, Function.Bijective (fun c => L (r,c))
  col : ∀ c, Function.Bijective (fun r => L (r,c))

/-- The basis is fixed throughout the square. Phases may vary by cell. -/
structure Realizes (s : Square n) (B : Basis n) (L : Symbols n) (a : Cell n → ℂ) : Prop where
  latin : IsLatin L
  phase : ∀ x, ‖a x‖ = 1
  entry : ∀ x, s x = a x • B (L x)

def IsClassical (s : Square n) : Prop :=
  ∃ (B : Basis n) (L : Symbols n) (a : Cell n → ℂ), Realizes s B L a

namespace Realizes
variable {s : Square n} {B : Basis n} {L : Symbols n} {a : Cell n → ℂ}
  (h : Realizes s B L a)
include h

lemma ray_eq (x : Cell n) : ray (s x) = ray (B (L x)) := by
  have ha := norm_ne_zero_iff.mp ((h.phase x).trans_ne one_ne_zero)
  exact ((ray_eq_iff _ _).mpr ⟨a x,ha,h.entry x⟩).symm

lemma row_eq (r : Fin n) : rowRays s r = Set.range (fun k => ray (B k)) := by
  ext p
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨L (r,c), (h.ray_eq _).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨c,hc⟩ := (h.latin.row r).surjective k
    exact ⟨c,(h.ray_eq _).trans (congrArg (fun j => ray (B j)) hc)⟩

end Realizes

private lemma eq_ray_of_label {s : Square n} {B : Basis n} {L : Symbols n}
    (hL : ∀ x, ray (B (L x)) = ray (s x)) {x y : Cell n} (he : L x = L y) :
    ray (s x) = ray (s y) := by
  rw [← hL, ← hL, he]

lemma IsSquare.inner_ne_of_ray_eq {s : Square n} (h : IsSquare s)
    {x y : Cell n} (he : ray (s x) = ray (s y)) : inner ℂ (s x) (s y) ≠ 0 := by
  have e := (h.overlap_eq_one_iff x y).mpr he
  exact norm_ne_zero_iff.mp (e.trans_ne one_ne_zero)

private lemma latin_of_labels {s : Square n} (h : IsSquare s)
    {B : Basis n} {L : Symbols n} (hL : ∀ x, ray (B (L x)) = ray (s x)) : IsLatin L := by
  constructor
  · intro r
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro c d he
    by_contra hcd
    have ne : (r,c) ≠ (r,d) := fun e => hcd (congrArg Prod.snd e)
    exact h.inner_ne_of_ray_eq (eq_ray_of_label hL he) (h.along_row ne rfl)
  · intro c
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro r q he
    by_contra hrq
    have ne : (r,c) ≠ (q,c) := fun e => hrq (congrArg Prod.fst e)
    exact h.inner_ne_of_ray_eq (eq_ray_of_label hL he) (h.along_col ne rfl)

/-- Equality of row ray sets is precisely representation by a single basis
with a Latin labeling and unit phases. -/
theorem classical_iff_rows {s : Square n} (h : IsSquare s) :
    IsClassical s ↔ ∀ r q : Fin n, rowRays s r = rowRays s q := by
  constructor
  · rintro ⟨B,L,a,e⟩ r q
    exact (e.row_eq r).trans (e.row_eq q).symm
  · intro same
    have cover : ∃ B : Basis n, ∀ x : Cell n, ∃ k, ray (B k) = ray (s x) := by
      cases isEmpty_or_nonempty (Fin n) with
      | inl he =>
        exact ⟨EuclideanSpace.basisFun (Fin n) ℂ, fun x => isEmptyElim x.1⟩
      | inr ne =>
        obtain ⟨r⟩ := ne
        obtain ⟨B,hB⟩ := h.row r
        refine ⟨B,fun x => ?_⟩
        have hx : ray (s x) ∈ rowRays s x.1 := ⟨x.2,rfl⟩
        rw [same x.1 r] at hx
        rw [hB]
        exact hx
    obtain ⟨B,hB⟩ := cover
    choose L hL using hB
    have scalars (x : Cell n) : ∃ a : ℂ, s x = a • B (L x) := by
      obtain ⟨a,_,ha⟩ := (ray_eq_iff _ _).mp (hL x)
      exact ⟨a,ha⟩
    choose a ha using scalars
    refine ⟨B,L,a,⟨latin_of_labels h hL, ?_, ha⟩⟩
    intro x
    have unit := h.unit x
    rw [ha x, norm_smul, B.orthonormal.norm_eq_one, mul_one] at unit
    exact unit

theorem classical_iff {s : Square n} (h : IsSquare s) :
    IsClassical s ↔ ¬IsNonclassical s := by
  rw [classical_iff_rows h]
  simp [IsNonclassical]

/-- Equivalently, one unitary sends the entire square to the coordinate
vectors of an ordinary Latin square, up to individual unit phases. -/
theorem classical_iff_unitary (s : Square n) :
    IsClassical s ↔ ∃ (U : Space n ≃ₗᵢ[ℂ] Space n) (L : Symbols n) (a : Cell n → ℂ),
      IsLatin L ∧ (∀ x, ‖a x‖ = 1) ∧
        ∀ x, U (s x) = a x • EuclideanSpace.single (L x) (1 : ℂ) := by
  constructor
  · rintro ⟨B,L,a,h⟩
    refine ⟨B.repr,L,a,h.latin,h.phase,fun x => ?_⟩
    rw [h.entry x, LinearIsometryEquiv.map_smul, B.repr_self]
  · rintro ⟨U,L,a,hl,ha,he⟩
    refine ⟨(EuclideanSpace.basisFun (Fin n) ℂ).map U.symm,L,a,⟨hl,ha,fun x => ?_⟩⟩
    apply U.injective
    rw [he x, LinearIsometryEquiv.map_smul, OrthonormalBasis.map_apply,
      U.apply_symm_apply, EuclideanSpace.basisFun_apply]

/-- The same cell labels work for every pair of outputs simultaneously.
Orthogonality of ordinary Latin squares means each ordered pair of
symbols occurs exactly once. -/
def HasClassicalLabels (v : Family t n) : Prop :=
  ∃ (B : Fin t → Basis n) (L : Fin t → Symbols n) (a : Fin t → Cell n → ℂ),
    (∀ i, Realizes (v i) (B i) (L i) (a i)) ∧
    ∀ i j, i ≠ j → Function.Bijective (fun x => (L i x, L j x))

theorem IsFamily.classical_labels_iff {v : Family t n} (h : IsFamily v) :
    HasClassicalLabels v ↔ ∀ i, IsClassical (v i) := by
  constructor
  · rintro ⟨B,L,a,he,_⟩ i
    exact ⟨B i,L i,a i,he i⟩
  · intro all
    unfold IsClassical at all
    choose B L a he using all
    refine ⟨B,L,a,he,fun i j hij => ?_⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro x y heq
    obtain ⟨hi,hj⟩ := Prod.mk.inj heq
    have hit (k : Fin t) (hk : L k x = L k y) :
        inner ℂ (v k x) (v k y) ≠ 0 := by
      apply (h.square k).inner_ne_of_ray_eq
      rw [(he k).ray_eq, (he k).ray_eq, hk]
    by_contra hxy
    exact hit j hj ((h.pair i j hij).exclusive hxy (hit i hi))

end Nonclassical
