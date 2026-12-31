import EvenDilation

/-!
The two halves of a closed symmetric contour. Companion study for TurmiteLean.
The half-lap observation is credited to rayhandestian/slow-ants, docs/mirror.md.
The definitions and the local reversal identity are from Draft 4, revision 7fc924c.
-/

namespace TurmiteLean.EvenDilation.HalfLap
open TurmiteLean.Highways

variable {r : Cell → Rotor} {L : Nat}

/-- Forward and reversed indices on the based contour. -/
theorem reverseIndex (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j ≤ L) :
    mirrorPosition (follow r home (L-j)) = follow r home j := by
  induction j with
  | zero => rw [Nat.sub_zero, C.back, mirrorPosition_home]; rfl
  | succ j ih =>
    have h := ih (by omega)
    have e : follow r home (L-j) = next r (follow r home (L-(j+1))) := by
      exact (congrArg (follow r home) (show L-j = L-(j+1)+1 by omega))
    rw [e] at h
    rw [follow, ← h, next_mirror r sym]

theorem noMiddleTurn (r : Cell → Rotor) (p : Position) :
    mirrorPosition (next r p) ≠ p := by
  intro h
  have e := congrArg Prod.snd h
  obtain ⟨x,s⟩ := p
  change mirrorSide (Parity.turn (r x) s).opposite = s at e
  cases s <;> cases h' : r x <;>
    simp [h', Parity.turn, Parity.turnLeft, Parity.turnRight, Side.opposite, mirrorSide] at e

theorem evenLength (C : Closed r L) (sym : ∀ x, r (mirror x) = r x) :
    L = 2*(L/2) := by
  apply Classical.byContradiction; intro h
  have e := reverseIndex C sym (j := L/2) (by omega)
  rw [show L-L/2 = L/2+1 by omega, follow] at e
  exact noMiddleTurn _ _ e

/-- Within a lap the only mirror-line crossings are home and the midpoint. -/
theorem fixedExactly (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) :
    mirrorPosition (follow r home j) = follow r home j ↔ j = 0 ∨ j = L/2 := by
  have e := reverseIndex C sym (j := j) (by omega)
  have ev := evenLength C sym
  constructor
  · intro h
    by_cases z : j = 0
    · exact Or.inl z
    · have eq := mirrorPosition_twice (follow r home (L-j))
      rw [e,h] at eq
      have := C.distinct hj (show L-j < L by omega) eq
      omega
  · rintro (rfl | rfl)
    · exact mirrorPosition_home
    · rwa [show L-L/2 = L/2 by omega] at e

theorem crossingDown (p : Position) (s : Side) (upper : 0 ≤ p.1.2)
    (lower : (neighbour p.1 s).2 < 0) :
    mirrorPosition (neighbour p.1 s,s) = (neighbour p.1 s,s) := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  change 0 ≤ y at upper
  cases s <;>
    simp [neighbour, mirrorPosition, mirror, mirrorSide, Side.opposite] at lower ⊢ <;> omega

theorem firstHalf (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L/2) : 0 ≤ (follow r home j).1.2 := by
  induction j with
  | zero => exact Int.le_refl 0
  | succ j ih =>
    apply Classical.byContradiction; intro h
    have hx := crossingDown (follow r home j)
      (Parity.turn (r (follow r home j).1) (follow r home j).2)
      (ih (by omega)) (Int.not_le.mp h)
    have := (fixedExactly C sym (j := j+1) (by omega)).mp hx
    omega

theorem previousCell (p : Position) (s : Side) :
    (mirrorPosition (neighbour p.1 s,s)).1 = mirror p.1 := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  cases s <;> simp [mirrorPosition, neighbour, mirror, Side.opposite]

/-- Time j and time L-1-j refer to pre-move cells. -/
theorem cellsReverse (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) :
    (follow r home j).1 = mirror (follow r home (L-1-j)).1 := by
  have h := congrArg Prod.fst (reverseIndex C sym (j := j) (by omega))
  rw [show L-j = L-1-j+1 by omega, follow] at h
  exact h.symm.trans (previousCell (follow r home (L-1-j))
    (Parity.turn (r (follow r home (L-1-j)).1) (follow r home (L-1-j)).2))

theorem upperIff (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) : 0 ≤ (follow r home j).1.2 ↔ j < L/2 := by
  refine ⟨?_, firstHalf C sym⟩
  intro h
  apply Classical.byContradiction; intro ge
  have ev := evenLength C sym
  have h' := firstHalf C sym (j := L-1-j) (by omega)
  rw [cellsReverse C sym hj] at h
  change 0 ≤ -1 - (follow r home (L-1-j)).1.2 at h
  omega

end TurmiteLean.EvenDilation.HalfLap

