import TurmiteLean.Highways.SingleRight.KernelMachine

/-! Replay two endpoints together, rejecting any disagreement on the
winning corner even if the headings later come back into agreement. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

structure Pair where
  lo : Grid
  hi : Grid
  agree : Bool

def origin (o : Nat) : Pair := ⟨start o,start o,true⟩

def pair (s : Pair) (a b : Grid) : Pair := ⟨a,b,s.agree && decide (a.h = b.h)⟩

def next (m n : Nat) (s : Pair) :=
  pair s (advance m s.lo) (advance n s.hi)

def stop (m n : Nat) (s : Pair) :=
  pair s (finish m s.lo) (finish n s.hi)

def many (m n : Nat) : Nat → Pair → Pair
  | 0, s => s
  | i+1, s => many m n i (next m n s)

theorem chain {m n i j : Nat} {a b c : Pair} (p : many m n i a = b)
    (q : many m n j b = c) : many m n (i+j) a = c := by
  subst b c
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact @ih (next m n a)

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval
