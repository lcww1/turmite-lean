import TurmiteLean.Highways.GrowingStrips.Seed
namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

/-- Evaluate an opening of a periodic word without constructing its long lookup list. -/
def periodicAdvance (w : Word) (last : Nat) (s : Tape) : Option Tape :=
  let scale := 4096^s.row
  let high := s.here / scale
  let old := high%4096
  if old<last+1 ∧ old+1<4096 then
    move {s with here:=s.here%scale+scale*(4096*(high/4096)+(old+1))}
      (Parity.turn (w.turns[old%w.turns.length]?.getD .left) s.dir)
  else none

private theorem periodicAdvance_eq (w : Word) (last : Nat) (s : Tape) :
    periodicAdvance w last s=fastAdvance (prefixOf w last) s := by
  simp only [periodicAdvance,fastAdvance,prefixOf,List.length_map,List.length_range]
  split <;> rename_i h
  · simp [h.1]
  · rfl

def periodicReplay (w : Word) (last roof : Nat) : Nat → Tape → Option Tape
  | 0,s => some s
  | n+1,s => if s.row<roof then (periodicAdvance w last s).bind (periodicReplay w last roof n) else none

theorem periodicReplay_eq (w : Word) (last roof t : Nat) (s : Tape) :
    periodicReplay w last roof t s=replay (prefixOf w last) roof t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [periodicReplay,replay,periodicAdvance_eq,funext ih]

def periodicDecision (w : Word) (last roof n : Nat) (a b : Tape) :
    Decidable (replay (prefixOf w last) roof n a=some b) :=
  decidable_of_iff (periodicReplay w last roof n a=some b) (by rw [periodicReplay_eq])

end TurmiteLean.Highways.GrowingStrips
