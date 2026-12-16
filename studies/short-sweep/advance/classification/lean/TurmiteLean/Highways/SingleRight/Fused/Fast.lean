import TurmiteLean.Highways.SingleRight.Horizontal

/-!
# Two-lane compressed right steps

Each row stores two adjacent distances from the next right hand turn
in a 24-bit slice. Distances count down in parallel. The winning lane resets.
The FIFO of rows is the ordinary kernel machine, with its guard unchanged.
-/
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Fast

def packed (m r k : Nat) :=
  Nat.xor (Nat.mod (Nat.shiftRight r k) 16777216) (Nat.mul m 4097)

def update (r k old new : Nat) :=
  Nat.xor r (Nat.shiftLeft (Nat.xor old new) k)

def goN (z : Grid) (lo hi t : Nat) : Grid :=
  ⟨Nat.succ z.x,z.y+1,.east,hi,top z.above,lo::z.below,pop z.above,
   Nat.add z.clock t,z.ok⟩

def goW (z : Grid) (lo hi t : Nat) : Grid :=
  ⟨Nat.pred z.x,z.y+1,.north,hi,top z.above,lo::z.below,pop z.above,
   Nat.add z.clock t,z.ok && Nat.ble 1 z.x⟩

def goS (z : Grid) (lo hi t : Nat) : Grid :=
  ⟨Nat.pred z.x,z.y-1,.west,top z.below,lo,pop z.below,hi::z.above,
   Nat.add z.clock t,z.ok && Nat.ble 1 z.x⟩

def goE (z : Grid) (lo hi t : Nat) : Grid :=
  ⟨Nat.succ z.x,z.y-1,.south,top z.below,lo,pop z.below,hi::z.above,
   Nat.add z.clock t,z.ok⟩

def next (m : Nat) (z : Grid) : Grid :=
  let k := Nat.mul z.x 12
  let l := packed m z.low k
  let u := packed m z.high k
  let a := Nat.shiftRight u 12
  let b := Nat.mod u 4096
  let c := Nat.mod l 4096
  let d := Nat.shiftRight l 12
  let q := smaller (smaller a b) (smaller c d)
  let drop := Nat.mul q 4097
  let init := Nat.succ m
  let right := Nat.shiftLeft init 12
  let cost := Nat.mul q 4
  match z.h with
  | .north =>
    bif Nat.beq a q then
      goN z (update z.low k l (Nat.sub l drop))
        (update z.high k u (Nat.sub (Nat.add u right) drop))
        (Nat.add cost 1)
    else bif Nat.beq b q then
      goW z (update z.low k l (Nat.sub l drop))
        (update z.high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096)))
        (Nat.add cost 2)
    else bif Nat.beq c q then
      goS z (update z.low k l (Nat.sub (Nat.add l init) drop))
        (update z.high k u (Nat.sub u (Nat.add drop 4097)))
        (Nat.add cost 3)
    else
      goE z (update z.low k l (Nat.sub (Nat.add l right) (Nat.add drop 1)))
        (update z.high k u (Nat.sub u (Nat.add drop 4097)))
        (Nat.add cost 4)
  | .west =>
    bif Nat.beq b q then
      goW z (update z.low k l (Nat.sub l drop))
        (update z.high k u (Nat.sub (Nat.add u init) drop))
        (Nat.add cost 1)
    else bif Nat.beq c q then
      goS z (update z.low k l (Nat.sub (Nat.add l init) drop))
        (update z.high k u (Nat.sub u (Nat.add drop 1)))
        (Nat.add cost 2)
    else bif Nat.beq d q then
      goE z (update z.low k l (Nat.sub (Nat.add l right) (Nat.add drop 1)))
        (update z.high k u (Nat.sub u (Nat.add drop 1)))
        (Nat.add cost 3)
    else
      goN z (update z.low k l (Nat.sub l (Nat.add drop 4097)))
        (update z.high k u (Nat.sub (Nat.add u right) (Nat.add drop 1)))
        (Nat.add cost 4)
  | .south =>
    bif Nat.beq c q then
      goS z (update z.low k l (Nat.sub (Nat.add l init) drop))
        (update z.high k u (Nat.sub u drop))
        (Nat.add cost 1)
    else bif Nat.beq d q then
      goE z (update z.low k l (Nat.sub (Nat.add l right) (Nat.add drop 1)))
        (update z.high k u (Nat.sub u drop))
        (Nat.add cost 2)
    else bif Nat.beq a q then
      goN z (update z.low k l (Nat.sub l (Nat.add drop 4097)))
        (update z.high k u (Nat.sub (Nat.add u right) drop))
        (Nat.add cost 3)
    else
      goW z (update z.low k l (Nat.sub l (Nat.add drop 4097)))
        (update z.high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096)))
        (Nat.add cost 4)
  | .east =>
    bif Nat.beq d q then
      goE z (update z.low k l (Nat.sub (Nat.add l right) drop))
        (update z.high k u (Nat.sub u drop))
        (Nat.add cost 1)
    else bif Nat.beq a q then
      goN z (update z.low k l (Nat.sub l (Nat.add drop 4096)))
        (update z.high k u (Nat.sub (Nat.add u right) drop))
        (Nat.add cost 2)
    else bif Nat.beq b q then
      goW z (update z.low k l (Nat.sub l (Nat.add drop 4096)))
        (update z.high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096)))
        (Nat.add cost 3)
    else
      goS z (update z.low k l (Nat.sub (Nat.add l init) (Nat.add drop 4096)))
        (update z.high k u (Nat.sub u (Nat.add drop 4097)))
        (Nat.add cost 4)

def run (m : Nat) : Nat → Grid → Grid
  | 0, z => z
  | i+1, z => run m i (next m z)

theorem join {m i j : Nat} {a b c : Grid} (p : run m i a = b)
    (q : run m j b = c) : run m (i+j) a = c := by
  subst b c
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact @ih (next m a)
end TurmiteLean.Highways.SingleRight.KernelMachine.Fast
