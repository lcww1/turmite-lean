import TurmiteLean.Parity.RingTrips

/-! A trip end can reach a site off the first ring after either
one boundary read or two. For the latter, both turns matter. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

def readTurn (σ : SymbolField) (t : Nat) :=
  rotorOf ((W σ t).symbols (W σ t).cell)

private theorem around (c : Cell) (d : Side) (r : Rotor) :
    neighbour (neighbour (neighbour c d) (turn r d)) (turn r (turn r d)) =
      neighbour c (turn r d) := by
  cases d <;> cases r <;> simp [turn,turnLeft,turnRight,neighbour]

/-- Equal consecutive turns complete three sides of a unit square. -/
theorem folded (σ : SymbolField) (t : Nat) (same : readTurn σ (t+1) = readTurn σ (t+2)) :
    Adjacent (W σ t).cell (W σ (t+3)).cell := by
  let d := exitSide (W σ t)
  let r := readTurn σ (t+1)
  refine ⟨turn r d,?_⟩
  change neighbour (W σ t).cell (turn r d) =
    neighbour (neighbour (neighbour (W σ t).cell d) (turn r d))
      (turn (readTurn σ (t+2)) (turn r d))
  rw [← same]
  exact (around _ _ _).symm

/-- This condition applies to either end, with times always increasing. -/
def Across (σ : SymbolField) (a n t : Nat) :=
  let N := departureCount σ a n
  let x := (W σ t).cell
  let y := (W σ (t+3)).cell
  (Core N x ∧ Second N y) ∨ (Second N x ∧ Core N y)

theorem opposite (σ : SymbolField) (a n t : Nat) (h : Across σ a n t) :
    readTurn σ (t+1) ≠ readTurn σ (t+2) := by
  intro same
  have edge := folded σ t same
  rcases h with ⟨core,pos,small,away,_⟩|⟨⟨pos,small,away,_⟩,core⟩
  · exact away ⟨pos,small,_,core,edge⟩
  · exact away ⟨pos,small,_,core,adjacency_symmetric edge⟩

/-- The rotor test uses the starting phase and actual intervening
departure count. In particular, two intervening increments always flip it. -/
def changed (σ : SymbolField) (u d : Nat) (x : Cell) :=
  rotorOf ((W σ u).symbols x + increment (departureCount σ u d x)) ≠
    rotorOf ((W σ u).symbols x)

theorem two_flip (σ : SymbolField) (u d : Nat) (x : Cell)
    (two : departureCount σ u d x = 2) : changed σ u d x := by
  unfold changed
  rw [two,rotorOf_add_two]
  exact switchRotor_ne _

private theorem change_iff (σ : SymbolField) (u d : Nat)
    (same : (W σ (u+d)).cell = (W σ u).cell) :
    changed σ u d (W σ u).cell ↔ readTurn σ (u+d) ≠ readTurn σ u := by
  unfold changed readTurn
  rw [same,W_symbols_interval σ u d (W σ u).cell]
  rfl

/-- Reusing the same directed pair of boundary sites on another
successful three-step leg requires both rotor changes or neither. -/
theorem paired_retry (σ : SymbolField) (a n t d : Nat) (first : Across σ a n t)
    (next : Across σ a n (t+d))
    (x : (W σ (t+d+1)).cell = (W σ (t+1)).cell)
    (y : (W σ (t+d+2)).cell = (W σ (t+2)).cell) :
    changed σ (t+1) d (W σ (t+1)).cell ↔ changed σ (t+2) d (W σ (t+2)).cell := by
  have step (p q r s : Rotor) : p ≠ q → r ≠ s → (r ≠ p ↔ s ≠ q) := by
    cases p <;> cases q <;> cases r <;> cases s <;> decide
  rw [change_iff σ (t+1) d (by rwa [show t+1+d = t+d+1 by omega]),
      change_iff σ (t+2) d (by rwa [show t+2+d = t+d+2 by omega]),
      show t+1+d = t+d+1 by omega,show t+2+d = t+d+2 by omega]
  exact step _ _ _ _ (opposite σ a n t first) (opposite σ a n _ next)

/-- Restrict the two ends to at most two first-ring departures.
The site reached from the chosen end must be the first light site
beyond that ring along a leg of first-ring sites. -/
def near (σ : SymbolField) (a n s : Nat) (z : Cell) :=
  ∃ v t, Trip σ a n s v ∧ s+1 < t ∧ t+1 < v ∧ (W σ t).cell = z ∧
    departureCount σ a n z ≤ 32 ∧ ¬ Boundary (departureCount σ a n) z ∧
    ((t ≤ s+3 ∧ ∀ j, s < j → j < t → Boundary (departureCount σ a n) (W σ j).cell) ∨
     (v ≤ t+3 ∧ ∀ j, t < j → j < v → Boundary (departureCount σ a n) (W σ j).cell))

theorem near_terminal {σ : SymbolField} {a n s : Nat} {z : Cell}
    (h : near σ a n s z) : terminal σ a n s z := by
  obtain ⟨v,t,p,l,r,rfl,small,away,⟨_,left⟩|⟨_,right⟩⟩ := h
  · exact p.first t (by omega) (by omega) small away left
  · exact p.last t (by omega) (by omega) small away right

/-- Every three-step option in a short-end assignment has the
opposite-turn property, on either leg. -/
theorem near_shape {σ : SymbolField} {a n s : Nat} {z : Cell}
    (h : near σ a n s z) :
    ∃ v t, Trip σ a n s v ∧ (W σ t).cell = z ∧
      (t = s+2 ∨ v = t+2 ∨
       (t = s+3 ∧ readTurn σ (s+1) ≠ readTurn σ (s+2)) ∨
       (v = t+3 ∧ readTurn σ (t+1) ≠ readTurn σ (t+2))) := by
  have sec : Second (departureCount σ a n) z :=
    (near_terminal h).elim physical_second physical_second
  obtain ⟨v,t,p,l,r,rfl,_,_,sides⟩ := h
  refine ⟨v,t,p,rfl,?_⟩
  rcases sides with ⟨le,_⟩|⟨le,_⟩
  · by_cases d : t = s+2
    · exact .inl d
    have e : t = s+3 := by omega
    rw [e] at sec
    exact .inr (.inr (.inl ⟨e,opposite σ a n s (.inl ⟨p.departs,sec⟩)⟩))
  · by_cases d : v = t+2
    · exact .inr (.inl d)
    have e : v = t+3 := by omega
    have ret := p.returns
    rw [e] at ret
    exact .inr (.inr (.inr ⟨e,opposite σ a n t (.inr ⟨sec,ret⟩)⟩))

theorem short_credit (σ : SymbolField) (a n : Nat) (rs : List Row)
    (nd : (rs.map Prod.fst).Nodup) (valid : ∀ r ∈ rs, Valid (near σ a n) r) :
    (∃ xs, Select (rs.map Prod.snd) xs ∧ xs.Nodup ∧ xs.length = rs.length) ∧
      rs.length ≤ (ring σ a n true).length := by
  apply trip_credit σ a n rs nd
  intro r hr
  obtain ⟨d,x,y⟩ := valid _ hr
  exact ⟨d,near_terminal x,near_terminal y⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring
