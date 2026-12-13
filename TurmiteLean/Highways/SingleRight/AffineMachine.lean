import TurmiteLean.Highways.SingleRight.KernelMachine

/-!
# One square machine for all n = 690 + k

A stored digit b + 2048*s means b+s*k. The missing values between the two
legal ranges detect a borrow from the slope, including a tie won too late.
The ordinary scalar machine runs at k = 2048. We also accumulate the
coefficient of k in the clock and reject any invalid residual.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Affine

def clean (a : Nat) : Bool := Nat.ble (Nat.mod a 2048) 689

def check (v : Four) := clean v.a && clean v.b && clean v.c && clean v.d

structure Snapshot where
  grid : Grid
  slope : Nat
  safe : Bool

def origin (o : Nat) : Snapshot := ⟨start o,0,true⟩

def update (resetValue : Nat) (s : Snapshot) : Snapshot :=
  let z := s.grid
  let r := sweep resetValue z.h (order z.h (corners 2736 z))
  ⟨place 2736 z r, Nat.add s.slope (Nat.mul 4 (Nat.div r.moves 8192)),
    s.safe && check r.vals⟩

def next (s : Snapshot) : Snapshot :=
  let t := update 2737 s
  ⟨hop t.grid,t.slope,t.safe⟩

def stop (s : Snapshot) : Snapshot := update 0 s

def many : Nat → Snapshot → Snapshot
  | 0, z => z
  | i+1, z => many i (next z)

theorem chain {i j : Nat} {a b c : Snapshot} (p : many i a = b)
    (q : many j b = c) : many (i+j) a = c := by
  subst b c
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact @ih (next a)

end TurmiteLean.Highways.SingleRight.KernelMachine.Affine
