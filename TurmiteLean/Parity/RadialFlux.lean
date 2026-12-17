import TurmiteLean.Parity.OutwardLimit
import TurmiteLean.Parity.AxisHistory
import TurmiteLean.Parity.HeavyNeighbours

/-! Local crossing flux for arbitrary clocks. The two endpoints may
be on different laps and the head need not return to its initial pose. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

def pin (w : WalkerState) (x : Cell) (d : Side) : Nat :=
  if w.cell = x ∧ w.heading.opposite = d then 1 else 0

def outPin (w : WalkerState) (x : Cell) (d : Side) : Nat :=
  if w.cell = x ∧ exitSide w = d then 1 else 0

/-- Physical crossings on one undirected edge, counted once. -/
def edge (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :=
  (W σ (a+n)).counters ⟨x,d⟩ - (W σ a).counters ⟨x,d⟩

theorem twin (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    edge σ a n x d = edge σ a n (neighbour x d) d.opposite := by
  unfold edge
  rw [← W_crossConsistent σ (a+n) ⟨x,d⟩,← W_crossConsistent σ a ⟨x,d⟩]
  rfl

/-- Charge both incident sides to the clock at the centre of the turn.
The first input may predate the interval. -/
def ports (σ : SymbolField) (a : Nat) (x : Cell) (d : Side) : Nat → Nat
  | 0 => 0
  | n+1 => ports σ a x d n + pin (W σ (a+n)) x d + outPin (W σ (a+n)) x d

private theorem update (w : WalkerState) (x : Cell) (d : Side) :
    (step w).counters ⟨x,d⟩ =
    w.counters ⟨x,d⟩ + outPin w x d + pin (step w) x d := by
  have ne := neighbour_ne w.cell (exitSide w)
  simp only [step,outPin,pin,cross,HalfEdge.mk.injEq]
  grind

theorem shift (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    edge σ a n x d + pin (W σ a) x d =
    ports σ a x d n + pin (W σ (a+n)) x d := by
  induction n with
  | zero => simp [edge,ports]
  | succ n ih =>
    have mono := W_counters_mono σ ⟨x,d⟩ (Nat.le_add_right a n)
    unfold edge at ih ⊢
    rw [ports,← Nat.add_assoc]
    have eq : W σ (a+n+1) = step (W σ (a+n)) := rfl
    rw [eq,update]
    omega

private theorem pair_step (w : WalkerState) (x : Cell) (d : Side) :
    pin w x d + outPin w x d + pin w x d.opposite + outPin w x d.opposite =
      if w.cell = x then 1 else 0 := by
  by_cases pos : w.cell = x
  · simp only [pin,outPin,pos,exitSide,true_and,ite_true]
    cases w.heading <;> cases d <;> cases rotorOf (w.symbols x) <;> decide
  · simp [pin,outPin,pos]

theorem total (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    ports σ a x d n + ports σ a x d.opposite n = departureCount σ a n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ports,ports]
    have h := pair_step (W σ (a+n)) x d
    by_cases p : (W σ (a+n)).cell = x
    · rw [departureCount_succ_of_eq σ a n x p]
      rw [ite_eq_left p] at h
      omega
    · rw [departureCount_succ_of_ne σ a n x p]
      rw [ite_eq_right p] at h
      omega

def ends (w : WalkerState) (x : Cell) (d : Side) := pin w x d + pin w x d.opposite

/-- The open-interval extension of the two opposite-edge visit identities. -/
theorem degree (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) :
    edge σ a n x d + edge σ a n x d.opposite + ends (W σ a) x d =
      departureCount σ a n x + ends (W σ (a+n)) x d := by
  have := shift σ a n x d
  have := shift σ a n x d.opposite
  have := total σ a n x d
  unfold ends
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
