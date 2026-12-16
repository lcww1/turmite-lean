import TurmiteLean.Parity.RingPorts

/-! Two cells, two read counts, sixteen possible joint phases.
An event in a schedule is the number of earlier departures at each
of the two sites before the respective read, reduced modulo four. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

abbrev Point := Symbol × Symbol

def state (p v : Point) : Point := (p.1 + v.1,p.2 + v.2)

def turns (p v : Point) : Rotor × Rotor :=
  (rotorOf (state p v).1,rotorOf (state p v).2)

/-- With unrestricted initial phases, LL translates to any desired
pair of turns by shifting one or both coordinates by two. -/
def shift : Rotor → Symbol → Symbol
  | .left,s => s
  | .right,s => s+2

theorem window (r : Rotor) (p i : Symbol) :
    rotorOf (p+i) = r ↔ rotorOf (shift r p + i) = .left := by
  cases r <;> revert p i <;> decide

def square (p v : Point) :=
  rotorOf (p.1+v.1) = .left ∧ rotorOf (p.2+v.2) = .left

theorem translate (r s : Rotor) (p v : Point) :
    turns p v = (r,s) ↔ square (shift r p.1,shift s p.2) v := by
  simp only [turns,state,Prod.mk.injEq,square,window r,window s]

def Covers (vs : List Point) := ∀ p : Point, ∃ v ∈ vs, square p v

/-- A support test on the cyclic 4 by 4 grid, independent of initial phases. -/
theorem covers_iff (vs : List Point) :
    Covers vs ↔ ∀ (p : Point) (r s : Rotor), ∃ v ∈ vs, turns p v = (r,s) := by
  constructor
  · intro all p r s
    obtain ⟨v,h,yes⟩ := all (shift r p.1,shift s p.2)
    exact ⟨v,h,(translate r s p v).mpr yes⟩
  · intro all p
    obtain ⟨v,h,yes⟩ := all p .left .left
    exact ⟨v,h,(translate _ _ _ _).mp yes⟩

/-- Even just the prescribed opposite word LR, at *every* initial
phase, requires the full test. No feasibility of altered walks is asserted. -/
theorem one_word (vs : List Point) (r s : Rotor) :
    Covers vs ↔ ∀ p, ∃ v ∈ vs, turns p v = (r,s) := by
  refine ⟨fun h p => (covers_iff vs).mp h p r s,?_⟩
  intro h p
  have inv (d : Rotor) (x : Symbol) : shift d (shift d x) = x := by
    cases d <;> revert x <;> decide
  obtain ⟨v,hv,yes⟩ := h (shift r p.1,shift s p.2)
  rw [translate] at yes
  exact ⟨v,hv,by simpa only [inv] using yes⟩

/-- Two schedule points two apart on each coordinate swap both
readings for every starting phase. They need not be consecutive. -/
theorem double_step (p v w : Point) (x : w.1 = v.1 + 2) (y : w.2 = v.2 + 2) :
    turns p w = (Tile.switchRotor (turns p v).1,Tile.switchRotor (turns p v).2) := by
  have flip (s i : Symbol) : rotorOf (s+(i+2)) = Tile.switchRotor (rotorOf (s+i)) := by
    revert s i; decide
  simp only [turns,state,x,y,flip]

/-- Sampling the diagonal alone can miss both productive words,
even if the sampled word contains many simultaneous flips. -/
theorem diagonal_miss (vs : List Point) (diag : ∀ v ∈ vs, v.1 = v.2) :
    ¬ Covers vs := by
  intro all
  obtain ⟨v,h,yes⟩ := (covers_iff vs).mp all (0,0) .left .right
  simp only [turns,state,diag v h,Prod.mk.injEq] at yes
  exact Rotor.noConfusion (yes.1.symm.trans yes.2)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync
