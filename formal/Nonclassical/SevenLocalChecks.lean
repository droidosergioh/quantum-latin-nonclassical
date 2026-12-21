import Nonclassical.SevenModuli
import Nonclassical.SevenDeletion
import Nonclassical.FlatChecks

/-! Conditional order-seven checks without the final eleven-point argument. -/

namespace Nonclassical.Checks
open Finset Seven

noncomputable def rayFrequency (s : Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7)) (x : Fin 7 × Fin 7) :=
  {z | Submodule.span ℂ {s x} = Submodule.span ℂ {s z}}.ncard

lemma frequency_eq (s : Square 7) (x : Cell 7) : rayFrequency s x = mult s x := by
  have eq : {z | Submodule.span ℂ {s x} = Submodule.span ℂ {s z}} =
      (↑(occ s x) : Set (Cell 7)) := by ext z; exact mem_occ.symm
  rw [rayFrequency,eq,Set.ncard_coe_finset,mult]

lemma width_eq (s : Square 7) (x : Cell 7) (p : Fin 7) :
    {b | inner ℂ (s x) (s (p,b)) ≠ 0}.ncard = (support s x p).card := by
  have eq : {b | inner ℂ (s x) (s (p,b)) ≠ 0} =
      (↑(support s x p) : Set (Fin 7)) := by ext b; exact mem_support.symm
  rw [eq,Set.ncard_coe_finset]

variable (v : Fin 3 → Fin 7 × Fin 7 → EuclideanSpace ℂ (Fin 7))
  (h : Conditions v) (i : Fin 3)

include h

theorem forbidden_block_check (r p : Fin 7) (I J : Finset (Fin 7))
    (rows : I.card = 3) (cols : J.card = 3)
    (left : ∀ a ∈ I, ∀ b, inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0 ↔ b ∈ J)
    (right : ∀ b ∈ J, ∀ a, inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0 ↔ a ∈ I) : False := by
  apply forbidden_block ((family_iff v).mpr h) i (r := r) (p := p) (R := I) (C := J)
  refine ⟨rows,cols,fun a ha => Finset.ext fun b => mem_support.trans (left a ha b),?_⟩
  exact fun b hb => Finset.ext fun a =>
    mem_support.trans ((not_congr inner_eq_zero_symm).trans (right b hb a))

variable (nc : ∃ r u, Set.range (fun c => Submodule.span ℂ {v i (r,c)}) ≠
    Set.range (fun c => Submodule.span ℂ {v i (u,c)}))

include nc

theorem deletion_check (r p : Fin 7) (ne : r ≠ p)
    (one : {b | rayFrequency (v i) (p,b) = 7}.ncard = 1) :
    3 ≤ {a | rayFrequency (v i) (r,a) ≠ 7 ∧
      {b | inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0}.ncard = 3}.ncard := by
  have f := (family_iff v).mpr h
  have eq : {b | rayFrequency (v i) (p,b) = 7} =
      (↑(fullCols (v i) p) : Set (Fin 7)) := by
    ext b
    rw [Set.mem_ofPred,frequency_eq,mem_coe,mem_fullCols]
  rw [eq,Set.ncard_coe_finset,← (f.square i).fullRays_card p] at one
  have rows : {a | rayFrequency (v i) (r,a) ≠ 7 ∧
      {b | inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0}.ncard = 3} =
      (↑(triples (transition (v i) r p) (kept (v i) r)) : Set (Fin 7)) := by
    ext a
    simp only [Set.mem_ofPred,mem_coe,frequency_eq,width_eq,triples,mem_filter,kept_iff,
      transition_row]
  rw [rows,Set.ncard_coe_finset]
  exact deletion_triples f (i := i) nc one ne

theorem width_four_check (r p : Fin 7) (ne : r ≠ p) (a : Fin 7) :
    rayFrequency (v i) (r,a) = 1 ∧
    {b | inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0}.ncard = 4 ∧
      ∀ b, inner ℂ (v i (r,a)) (v i (p,b)) ≠ 0 →
        ‖inner ℂ (v i (r,a)) (v i (p,b))‖ = 1/2 := by
  have f := (family_iff v).mpr h
  have w := weight_four f (i := i) nc
  rw [frequency_eq,width_eq]
  refine ⟨?_,w _ _ _ ne,?_⟩
  · apply (multiplicity_seven f i (r,a)).resolve_right
    intro full
    have pos : 0 < (fullRays (v i)).card :=
      card_pos.mpr ⟨_,mem_fullRays.mpr ⟨(r,a),full,rfl⟩⟩
    rw [no_full f (i := i) nc] at pos
    omega
  · intro b hit
    have eq := w.modulus (f.square i) ne (mem_support.mpr hit)
    unfold overlap at eq
    linarith only [eq]

theorem flat_seven_check :
    ∃ A : Fin 4 → Fin 7 × Fin 7 → Fin 7, FlatData A (v i) 2 := by
  obtain ⟨A,u⟩ := flat_of_nonclassical ((family_iff v).mpr h) (j := i) nc
  exact ⟨A,(flat_data_check A _ (by decide : 0 < 2)).mp u⟩

end Nonclassical.Checks

#print axioms Nonclassical.Seven.openCols
#print axioms Nonclassical.Seven.openCols_size
#print axioms Nonclassical.Seven.deleted
#print axioms Nonclassical.Seven.deletion_triples
#print axioms Nonclassical.Seven.no_one_by_deletion

#print axioms Nonclassical.Seven.WeightFour.equal
#print axioms Nonclassical.Seven.WeightFour.modulus
#print axioms Nonclassical.Seven.WeightFour.cap
#print axioms Nonclassical.Seven.flat_of_nonclassical

#print axioms Nonclassical.Checks.rayFrequency
#print axioms Nonclassical.Checks.frequency_eq
#print axioms Nonclassical.Checks.width_eq
#print axioms Nonclassical.Checks.forbidden_block_check
#print axioms Nonclassical.Checks.deletion_check
#print axioms Nonclassical.Checks.width_four_check
#print axioms Nonclassical.Checks.flat_seven_check
