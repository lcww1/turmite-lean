import TurmiteLean.Highways.SingleRight.DeltaRows
import TurmiteLean.Highways.SingleRight.LocalReuse

/-!
# Fast scalar reduction

Use primitive eliminators in the kernel. No machine-code evaluator is
required. The arguments to a continuation are the column, upward hop
count, heading, two active rows, the lower and upper stacks, clock and
guard. Recover the vertical coordinate once at the end of each block.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

abbrev Cont := Nat → Nat → Side → Nat → Nat → List Nat → List Nat → Nat → Bool → Grid

noncomputable def move (k : Cont) (x u : Nat) (lo hi : Nat) (bot topRows : List Nat)
    (clock : Nat) (ok : Bool) (winner : Side) : Grid :=
  Side.rec
    (k (Nat.succ x) (Nat.succ u) .east hi (top topRows) (lo::bot) (pop topRows) clock ok)
    (k (Nat.succ x) u .south (top bot) lo (pop bot) (hi::topRows) clock ok)
    (k (Nat.sub x 1) u .west (top bot) lo (pop bot) (hi::topRows) clock (ok && Nat.ble 1 x))
    (k (Nat.sub x 1) (Nat.succ u) .north hi (top topRows) (lo::bot) (pop topRows)
      clock (ok && Nat.ble 1 x)) winner

abbrev Out := Nat → Nat → Nat → Nat → Nat → Side → Grid

noncomputable def choose (s a b c : Nat) (f : Out) (i j k : Side) : Grid :=
  let winA := f (Nat.xor a s) (Nat.xor b (Nat.sub b a)) (Nat.xor c (Nat.sub c a))
    (Nat.xor s (Nat.sub s a)) (Nat.add (Nat.mul 4 a) 1) i
  let winB := f (Nat.xor a (Nat.sub a (Nat.succ b))) (Nat.xor b s) (Nat.xor c (Nat.sub c b))
    (Nat.xor s (Nat.sub s b)) (Nat.add (Nat.mul 4 b) 2) j
  let winC := f (Nat.xor a (Nat.sub a (Nat.succ c))) (Nat.xor b (Nat.sub b (Nat.succ c)))
    (Nat.xor c s) (Nat.xor s (Nat.sub s c)) (Nat.add (Nat.mul 4 c) 3) k
  Bool.rec (Bool.rec winC winB (Nat.ble b c)) (Bool.rec winC winA (Nat.ble a c)) (Nat.ble a b)

noncomputable def step (m : Nat) (k : Cont) : Cont := fun x u h lo hi bot topRows t ok =>
  let i := Nat.mul 12 x
  let j := Nat.mul 12 (Nat.succ x)
  let a := Nat.xor (Nat.mod (Nat.shiftRight hi j) 4096) m
  let b := Nat.xor (Nat.mod (Nat.shiftRight hi i) 4096) m
  let c := Nat.xor (Nat.mod (Nat.shiftRight lo i) 4096) m
  let d := Nat.xor (Nat.mod (Nat.shiftRight lo j) 4096) m
  let put := fun a b c d dt => move k x u (changeRow lo x c d) (changeRow hi x b a)
    bot topRows (Nat.add t dt) ok
  Side.rec
    (choose (Nat.succ m) a b c put .north .west .south)
    (choose (Nat.succ m) d a b (fun d a b c => put a b c d) .east .north .west)
    (choose (Nat.succ m) c d a (fun c d a b => put a b c d) .south .east .north)
    (choose (Nat.succ m) b c d (fun b c d a => put a b c d) .west .south .east) h

noncomputable def loop (m : Nat) (y : Int) (n : Nat) : Cont :=
  Nat.rec (motive := fun _ => Cont)
    (fun x u h lo hi bot topRows t ok => ⟨x,y+↑(2*u),h,lo,hi,bot,topRows,t,ok⟩)
    (fun _ k => step m k) n

noncomputable def fast (m : Nat) : Nat → Grid → Grid
  | 0, a => a
  | n+1, a =>
    let z := advance m a
    loop m (z.y-n) n z.x 0 z.h z.low z.high z.below z.above z.clock z.ok

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
