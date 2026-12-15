import TurmiteLean.Parity.HeavyBudget

/-! A short return is one step out of K and one step back. Classify
the two neighbours used by an interior visit in the actual walk. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

/-- Exactly two core neighbours, one on each of the two axes. -/
structure Elbow (K : Cell → Bool) (c : Cell) (i o : Side) : Prop where
  entry : entryB (oddColour c) i = true
  exit : entryB (oddColour c) o = false
  sides : ∀ s, K (neighbour c s) = (s == i || s == o)

def inside (σ : SymbolField) (K : Cell → Bool) (t : Nat) := K (W σ t).cell

/-- A visit at t+1, with t and t+2 both in the observation window. -/
def visit (σ : SymbolField) (K : Cell → Bool) (c : Cell) (t : Nat) (x y : Bool) :=
  decide ((W σ (t+1)).cell = c) && (inside σ K t == x) && (inside σ K (t+2) == y)

def hits (σ : SymbolField) (K : Cell → Bool) (c : Cell) (a n : Nat) (x y : Bool) :=
  (List.range n).countP fun k => visit σ K c (a+k) x y

def returnRotor (i o : Side) : Rotor :=
  if turn .left i.opposite = o then .left else .right

private theorem table : ∀ (b : Bool) (i o h : Side) (r : Rotor),
    entryB b i = true → entryB b o = false → entryB b h.opposite = true →
    ((h.opposite == i || h.opposite == o) = (turn r h == i || turn r h == o) ↔
      r = returnRotor i o) := by
  intro b i o h r
  cases b <;> cases i <;> cases o <;> cases h <;> cases r <;> decide

/-- The same rotor gives the core-to-core and exterior-to-exterior
readings. The other rotor always gives a through visit. -/
theorem same_iff (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (t : Nat) (atC : (W σ (t+1)).cell = c) :
    inside σ K t = inside σ K (t+2) ↔
      rotorOf ((W σ (t+1)).symbols c) = returnRotor i o := by
  have arr : entryB (oddColour c) (W σ (t+1)).heading.opposite = true := by
    rw [← atC]
    exact arrival_W σ _
  have next : (W σ (t+2)).cell = neighbour (W σ (t+1)).cell
      (turn (rotorOf ((W σ (t+1)).symbols (W σ (t+1)).cell)) (W σ (t+1)).heading) := rfl
  unfold inside
  rw [W_pred_cell σ t,next,atC,corner.sides,corner.sides]
  exact table _ _ _ _ _ corner.entry corner.exit arr

/-- With one intervening read at this site, the two endpoint
classifications are complementary. Other clocks can be arbitrarily far apart. -/
theorem two_later (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (t d : Nat) (atC : (W σ (t+1)).cell = c)
    (again : (W σ (t+d+1)).cell = c) (two : departureCount σ (t+1) d c = 2) :
    inside σ K t = inside σ K (t+2) ↔ inside σ K (t+d) ≠ inside σ K (t+d+2) := by
  have phase := W_symbols_interval σ (t+1) d c
  change (W σ (t+1+d)).symbols c = (W σ (t+1)).symbols c +
    increment (departureCount σ (t+1) d c) at phase
  rw [two,show t+1+d = t+d+1 by omega] at phase
  rw [same_iff σ K c i o corner t atC,ne_eq,same_iff σ K c i o corner _ again,
    phase,rotorOf_add_two]
  cases rotorOf ((W σ (t+1)).symbols c) <;> cases returnRotor i o <;> decide

def credit (r : Rotor) (s : Symbol) : Nat :=
  if s.val = 0 then (if r = .left then 2 else 0)
  else if s.val = 2 then (if r = .left then 0 else 2) else 1

private theorem change_credit : ∀ (r : Rotor) (s : Symbol),
    (if rotorOf s = r then 1 else 0) + credit r (s+1) =
    (if rotorOf s = r then 0 else 1) + credit r s := by intro r; cases r <;> decide

private theorem credit_le : ∀ (r : Rotor) (s : Symbol), credit r s ≤ 2 := by intro r; cases r <;> decide

private theorem one (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (t : Nat) :
    (if visit σ K c t true true then 1 else 0) +
    (if visit σ K c t false false then 1 else 0) + credit (returnRotor i o) ((W σ (t+2)).symbols c) =
    (if visit σ K c t true false then 1 else 0) +
    (if visit σ K c t false true then 1 else 0) + credit (returnRotor i o) ((W σ (t+1)).symbols c) := by
  have up : (W σ (t+2)).symbols c = if c = (W σ (t+1)).cell then
      (W σ (t+1)).symbols c + 1 else (W σ (t+1)).symbols c := by
    change (if c = (W σ (t+1)).cell then _ else _) = _
    split <;> rfl
  rw [up]
  by_cases atC : (W σ (t+1)).cell = c
  · have same := same_iff σ K c i o corner t atC
    have step := change_credit (returnRotor i o) ((W σ (t+1)).symbols c)
    simp only [← same] at step
    rw [ite_eq_left atC.symm]
    cases h : inside σ K t <;> cases k : inside σ K (t+2) <;>
      simpa [visit,atC,h,k] using step
  · simp [visit,atC,Ne.symm atC]

/-- Exact endpoint correction for any window with n interior clocks.
The window starts at a and includes the two guard departures. -/
theorem balance (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (a n : Nat) :
    let H := hits σ K c a n
    H true true + H false false + credit (returnRotor i o) ((W σ (a+n+1)).symbols c) =
      H true false + H false true + credit (returnRotor i o) ((W σ (a+1)).symbols c) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have step := one σ K c i o corner (a+n)
    simp only [hits,countP_range_succ,show a+(n+1)+1 = a+n+2 by omega] at ih ⊢
    omega

theorem through_bound (σ : SymbolField) (K : Cell → Bool) (c : Cell) (i o : Side)
    (corner : Elbow K c i o) (a n : Nat) :
    let H := hits σ K c a n
    H true true + H false false ≤ H true false + H false true + 2 ∧
    H true false + H false true ≤ H true true + H false false + 2 := by
  have b := balance σ K c i o corner a n
  have := credit_le (returnRotor i o) ((W σ (a+n+1)).symbols c)
  have := credit_le (returnRotor i o) ((W σ (a+1)).symbols c)
  dsimp only at b ⊢
  omega

/-- A bay has at least three core neighbours. It can accommodate
several different ways to turn back. -/
def Bay (K : Cell → Bool) (c : Cell) :=
  ∃ i o z, i ≠ o ∧ z ≠ i ∧ z ≠ o ∧ K (neighbour c i) = true ∧
    K (neighbour c o) = true ∧ K (neighbour c z) = true

theorem short_geometry (σ : SymbolField) (K : Cell → Bool) (c : Cell) (t : Nat)
    (back : visit σ K c t true true = true) :
    (∃ i o, Elbow K c i o) ∨ Bay K c := by
  simp only [visit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,inside] at back
  obtain ⟨⟨eq,x⟩,y⟩ := back
  let i := (W σ (t+1)).heading.opposite
  let o := exitSide (W σ (t+1))
  have left : K (neighbour c i) = true := by rw [← eq,← W_pred_cell]; exact x
  have right : K (neighbour c o) = true := by rw [← eq]; exact y
  have hi : entryB (oddColour c) i = true := by rw [← eq]; exact arrival_W σ _
  have ho : entryB (oddColour c) o = false := by
    have out (b : Bool) (h : Side) (r : Rotor) :
        entryB b h.opposite = true → entryB b (turn r h) = false := by
      cases b <;> cases h <;> cases r <;> decide
    exact out _ _ _ hi
  have ne : i ≠ o := by intro e; rw [e,ho] at hi; contradiction
  by_cases third : ∃ z, z ≠ i ∧ z ≠ o ∧ K (neighbour c z) = true
  · obtain ⟨z,h,g,k⟩ := third
    exact .inr ⟨i,o,z,ne,h,g,left,right,k⟩
  · refine .inl ⟨i,o,hi,ho,?_⟩
    intro z
    by_cases h : z = i
    · simp [h,left]
    by_cases g : z = o
    · simp [g,right]
    have no : K (neighbour c z) ≠ true := fun k => third ⟨z,h,g,k⟩
    simp [h,g,no]

/-- Three successive readings can all return immediately only in a bay.
The endpoint assumption suffices, regardless of the middle turn. -/
theorem repeated_short (σ : SymbolField) (K : Cell → Bool) (c : Cell) (t d : Nat)
    (first : visit σ K c t true true = true)
    (third : visit σ K c (t+d) true true = true)
    (two : departureCount σ (t+1) d c = 2) : Bay K c := by
  rcases short_geometry σ K c t first with ⟨i,o,elbow⟩|bay
  · simp only [visit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at first third
    have flip := two_later σ K c i o elbow t d first.1.1 third.1.1 two
    exact False.elim ((flip.mp (first.1.2.trans first.2.symm)) (third.1.2.trans third.2.symm))
  · exact bay

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring
