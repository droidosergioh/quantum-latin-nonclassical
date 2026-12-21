module

public import Nonclassical.Incidence

/-!
# A finite description of simultaneous changes of basis

L is a partition into transversals. An involution m pairs selected labels,
with fixed points for untouched labels. The flag b is constant across
each edge joining paired classes, and takes both values for each paired
class. These are exactly cuts of their collinearity graphs.
-/

@[expose] public section
noncomputable section

namespace Nonclassical.Incidence
open Finset
variable {d n : ℕ} {A : Table d n} {s : Square n} {L : Symbols n}
    {m : Fin n → Fin n} {b : Cell n → Bool}

def Transversals (A : Table d n) (L : Symbols n) : Prop :=
  ∀ l, Function.Bijective (fun z : Fiber A l => L z.val)

/-- Purely finite conditions, no completion as part of the data. -/
structure IsPlan (A : Table d n) (L : Symbols n) (m : Fin n → Fin n) (b : Cell n → Bool) :
    Prop where
  latin : Transversals A L
  paired : Function.Involutive m
  base : ∀ i, ∃ z, L z = i ∧ b z = false
  used : ∀ i, m i ≠ i ↔ ∃ z, L z = i ∧ b z = true
  cut : ∀ z w, Collinear A z w → m (L z) = L w → b z = b w

/-- Count pairs via their smaller endpoint. -/
def starts (m : Fin n → Fin n) : Finset (Fin n) := univ.filter (fun i => i < m i)

def moved (m : Fin n → Fin n) : Finset (Fin n) := univ.filter (fun i => m i ≠ i)

def Encodes (s : Square n) (L : Symbols n) (b : Cell n → Bool) : Prop :=
  ∀ z w, ray (s z) = ray (s w) ↔ L z = L w ∧ b z = b w

def rayCount (s : Square n) : ℕ := (Set.range (fun z => ray (s z))).ncard

lemma mem_starts {i : Fin n} : i ∈ starts m ↔ i < m i := by simp [starts]
lemma mem_moved {i : Fin n} : i ∈ moved m ↔ m i ≠ i := by simp [moved]

lemma moved_card (hm : Function.Involutive m) :
    (moved m).card = 2 * (starts m).card := by
  have split : moved m = starts m ∪ (starts m).image m := by
    ext i
    rw [mem_moved,mem_union,mem_starts,mem_image]
    constructor
    · intro ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact Or.inr ⟨m i,mem_starts.mpr (by rw [hm]; exact lt),hm i⟩
      · exact Or.inl gt
    · rintro (lt | ⟨j,hj,rfl⟩)
      · exact lt.ne'
      · rw [hm]
        exact (mem_starts.mp hj).ne
  have dis : Disjoint (starts m) ((starts m).image m) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have lt := mem_starts.mp hi
    rw [hm] at lt
    exact (mem_starts.mp hj).not_ge lt.le
  rw [split,card_union_of_disjoint dis,card_image_of_injective _ hm.injective,two_mul]

lemma starts_bound (hm : Function.Involutive m) : 2 * (starts m).card ≤ n := by
  rw [← moved_card hm]
  simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (moved m))

private lemma range_count {I X Y : Type} (f : I → X) (g : I → Y)
    (eq : ∀ z w, f z = f w ↔ g z = g w) :
    (Set.range f).ncard = (Set.range g).ncard := by
  have surj (x : X) (hx : x ∈ Set.range f) : ∃ z, f z = x := hx
  choose r hr using surj
  refine Set.ncard_congr (fun x hx => g (r x hx)) (fun x hx => Set.mem_range_self _) ?_ ?_
  · intro x y hx hy he
    exact (hr x hx).symm.trans (((eq _ _).mpr he).trans (hr y hy))
  · rintro _ ⟨z,rfl⟩
    exact ⟨f z,Set.mem_range_self _,(eq _ _).mp (hr _ _)⟩

namespace IsPlan
variable (plan : IsPlan A L m b)
include plan

lemma flag {z : Cell n} (hz : b z = true) : m (L z) ≠ L z :=
  (plan.used _).mpr ⟨z,rfl,hz⟩

lemma distinct {z w : Cell n} (c : Collinear A z w) : L z ≠ L w := by
  obtain ⟨ne,j,he⟩ := c
  intro eq
  have e := (plan.latin (j,A j w)).injective
    (a₁ := ⟨z,he⟩) (a₂ := ⟨w,rfl⟩) eq
  exact ne (congrArg Subtype.val e)

theorem code_count : (Set.range (fun z => (L z,b z))).ncard = n + 2 * (starts m).card := by
  let T : Finset (Fin n × Bool) :=
    (univ.image (fun i => (i,false))) ∪ ((moved m).image (fun i => (i,true)))
  have eq : Set.range (fun z => (L z,b z)) = (↑T : Set (Fin n × Bool)) := by
    ext q
    obtain ⟨i,_ | _⟩ := q
    · simpa [T] using plan.base i
    · simpa [T,mem_moved] using (plan.used i).symm
  have dis : Disjoint (univ.image (fun i : Fin n => (i,false)))
      ((moved m).image (fun i => (i,true))) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp at hy
  rw [eq,Set.ncard_coe_finset]
  unfold T
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin,
    moved_card plan.paired]

theorem ray_count (enc : Encodes s L b) : rayCount s = n + 2 * (starts m).card := by
  rw [rayCount,← plan.code_count]
  exact range_count _ _ (fun z w => by rw [Prod.mk.injEq,enc])

end IsPlan

end Nonclassical.Incidence
