import Block
/-! Quarter-turn semantics and reduction of the raw departure counter
to the physical word's own colour modulus. -/
namespace StripMotion
open StripGeometry

def turn (r : Bool) (d : Cell) : Cell := if r then (d.2,-d.1) else (-d.2,d.1)

abbrev Table := Nat → Bool

def raw (v : Table) : Rule Nat := fun n d => (n+1,turn (v n) d)

/-- A nonempty word. The total function bit is consulted only inside
the finite set of colours. True means right. -/
structure Word where
  length : Nat
  pos : 0<length
  bit : Nat → Bool

namespace Word
variable (w : Word)
def cyclic (n : Nat) := w.bit (n%w.length)
def physical : Rule Nat := fun n d => ((n+1)%w.length,turn (w.bit n) d)

def project (s : State Nat) : State Nat := ⟨s.head,fun z=>s.tape z%w.length⟩

theorem next (s : State Nat) :
    w.project (step (raw w.cyclic) s)=step w.physical (w.project s) := by
  unfold project step
  dsimp [physical,raw,cyclic]
  congr 1
  funext z
  unfold write
  split
  · rw [Nat.mod_add_mod]
  · rfl

theorem run_project (s : State Nat) (t : Nat) :
    w.project (run (raw w.cyclic) s t)=run w.physical (w.project s) t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [run,run,ih,next]

end Word
end StripMotion
