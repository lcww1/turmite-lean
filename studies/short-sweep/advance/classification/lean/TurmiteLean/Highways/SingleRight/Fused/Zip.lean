import TurmiteLean.Highways.SingleRight.Fused.Fast

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Fast.Zip

abbrev Done := Nat → Int → Side → Nat → Nat → List Nat → List Nat → Nat → Bool → Grid

def lift (k : Done) (z : Grid) := k z.x z.y z.h z.low z.high z.below z.above z.clock z.ok

def step (cont : Done) (m x : Nat) (y : Int) (h : Side) (low high : Nat)
    (below above : List Nat) (clock : Nat) (ok : Bool) : Grid :=
  let k := Nat.mul x 12
  let l := packed m low k
  let u := packed m high k
  let a := Nat.shiftRight u 12
  let b := Nat.mod u 4096
  let c := Nat.mod l 4096
  let d := Nat.shiftRight l 12
  let q := smaller (smaller a b) (smaller c d)
  let drop := Nat.mul q 4097
  let init := Nat.succ m
  let right := Nat.shiftLeft init 12
  let cost := Nat.mul q 4
  match h with
  | .north =>
    bif Nat.beq a q then
      cont (Nat.succ x) (y+1) .east (update high k u (Nat.sub (Nat.add u right) drop)) (top above) ((update low k l (Nat.sub l drop))::below) (pop above)
        (Nat.add clock (Nat.add cost 1)) ok
    else bif Nat.beq b q then
      cont (Nat.pred x) (y+1) .north (update high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096))) (top above) ((update low k l (Nat.sub l drop))::below) (pop above)
        (Nat.add clock (Nat.add cost 2)) (ok && Nat.ble 1 x)
    else bif Nat.beq c q then
      cont (Nat.pred x) (y-1) .west (top below) (update low k l (Nat.sub (Nat.add l init) drop)) (pop below) ((update high k u (Nat.sub u (Nat.add drop 4097)))::above)
        (Nat.add clock (Nat.add cost 3)) (ok && Nat.ble 1 x)
    else
      cont (Nat.succ x) (y-1) .south (top below) (update low k l (Nat.sub (Nat.add l right) (Nat.add drop 1))) (pop below) ((update high k u (Nat.sub u (Nat.add drop 4097)))::above)
        (Nat.add clock (Nat.add cost 4)) ok
  | .west =>
    bif Nat.beq b q then
      cont (Nat.pred x) (y+1) .north (update high k u (Nat.sub (Nat.add u init) drop)) (top above) ((update low k l (Nat.sub l drop))::below) (pop above)
        (Nat.add clock (Nat.add cost 1)) (ok && Nat.ble 1 x)
    else bif Nat.beq c q then
      cont (Nat.pred x) (y-1) .west (top below) (update low k l (Nat.sub (Nat.add l init) drop)) (pop below) ((update high k u (Nat.sub u (Nat.add drop 1)))::above)
        (Nat.add clock (Nat.add cost 2)) (ok && Nat.ble 1 x)
    else bif Nat.beq d q then
      cont (Nat.succ x) (y-1) .south (top below) (update low k l (Nat.sub (Nat.add l right) (Nat.add drop 1))) (pop below) ((update high k u (Nat.sub u (Nat.add drop 1)))::above)
        (Nat.add clock (Nat.add cost 3)) ok
    else
      cont (Nat.succ x) (y+1) .east (update high k u (Nat.sub (Nat.add u right) (Nat.add drop 1))) (top above) ((update low k l (Nat.sub l (Nat.add drop 4097)))::below) (pop above)
        (Nat.add clock (Nat.add cost 4)) ok
  | .south =>
    bif Nat.beq c q then
      cont (Nat.pred x) (y-1) .west (top below) (update low k l (Nat.sub (Nat.add l init) drop)) (pop below) ((update high k u (Nat.sub u drop))::above)
        (Nat.add clock (Nat.add cost 1)) (ok && Nat.ble 1 x)
    else bif Nat.beq d q then
      cont (Nat.succ x) (y-1) .south (top below) (update low k l (Nat.sub (Nat.add l right) (Nat.add drop 1))) (pop below) ((update high k u (Nat.sub u drop))::above)
        (Nat.add clock (Nat.add cost 2)) ok
    else bif Nat.beq a q then
      cont (Nat.succ x) (y+1) .east (update high k u (Nat.sub (Nat.add u right) drop)) (top above) ((update low k l (Nat.sub l (Nat.add drop 4097)))::below) (pop above)
        (Nat.add clock (Nat.add cost 3)) ok
    else
      cont (Nat.pred x) (y+1) .north (update high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096))) (top above) ((update low k l (Nat.sub l (Nat.add drop 4097)))::below) (pop above)
        (Nat.add clock (Nat.add cost 4)) (ok && Nat.ble 1 x)
  | .east =>
    bif Nat.beq d q then
      cont (Nat.succ x) (y-1) .south (top below) (update low k l (Nat.sub (Nat.add l right) drop)) (pop below) ((update high k u (Nat.sub u drop))::above)
        (Nat.add clock (Nat.add cost 1)) ok
    else bif Nat.beq a q then
      cont (Nat.succ x) (y+1) .east (update high k u (Nat.sub (Nat.add u right) drop)) (top above) ((update low k l (Nat.sub l (Nat.add drop 4096)))::below) (pop above)
        (Nat.add clock (Nat.add cost 2)) ok
    else bif Nat.beq b q then
      cont (Nat.pred x) (y+1) .north (update high k u (Nat.sub (Nat.add u init) (Nat.add drop 4096))) (top above) ((update low k l (Nat.sub l (Nat.add drop 4096)))::below) (pop above)
        (Nat.add clock (Nat.add cost 3)) (ok && Nat.ble 1 x)
    else
      cont (Nat.pred x) (y-1) .west (top below) (update low k l (Nat.sub (Nat.add l init) (Nat.add drop 4096))) (pop below) ((update high k u (Nat.sub u (Nat.add drop 4097)))::above)
        (Nat.add clock (Nat.add cost 4)) (ok && Nat.ble 1 x)

def loop (m : Nat) : Nat → Done
  | 0 => Grid.mk
  | n+1 => step (loop m n) m

def run (m i : Nat) (z : Grid) := lift (loop m i) z

theorem one (cont : Done) (m : Nat) (z : Grid) :
    lift (step cont m) z = lift cont (Fast.next m z) := by
  cases e : z.h <;>
    simp only [lift,step,Fast.next,e,Bool.cond_eq_ite] <;>
    (repeat' split) <;> rfl

theorem correct (m i : Nat) (z : Grid) : run m i z = Fast.run m i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    change lift (step (loop m i) m) z = Fast.run m i (Fast.next m z)
    rw [one]
    exact ih _

theorem join {m i j : Nat} {a b c : Grid} (p : run m i a = b)
    (q : run m j b = c) : run m (i+j) a = c := by
  rw [correct] at p q ⊢
  exact Fast.join p q

end TurmiteLean.Highways.SingleRight.KernelMachine.Fast.Zip
