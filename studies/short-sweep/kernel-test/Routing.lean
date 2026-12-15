import Lean
/-! Benchmark. Kernel evaluation of the bitonic subroutine on actual traces.
No claim that this module establishes the semantics of the simulation. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Routing
def flags (hi : Nat) (j : Nat) : Nat := Nat.div hi (Nat.succ (Nat.shiftLeft 1 j))

def pairs (z hi up stride : Nat) : Nat :=
  let b := Nat.shiftRight z stride
  let v := Nat.sub (Nat.lor b hi) z
  let useSwap := Nat.land (Nat.xor v up) (flags hi stride)
  let switches := Nat.mul (Nat.shiftRight useSwap 63) 18446744073709551615
  let dif := Nat.land switches (Nat.xor z b)
  Nat.xor (Nat.xor z dif) (Nat.shiftLeft dif stride)

def merge (hi up : Nat) : Nat → Nat → Nat
  | 0, z => z
  | j+1, z => merge hi up j (pairs z hi up (Nat.shiftLeft 64 j))

def sortRounds (hi : Nat) : Nat → Nat → Nat
  | 0, z => z
  | j+1, z =>
    merge hi (Nat.xor hi (flags hi (Nat.shiftLeft 128 j))) (j+1) (sortRounds hi j z)

def route (m z : Nat) : Nat :=
  let width := Nat.shiftLeft 64 m
  let hi := Nat.shiftLeft (Nat.div (Nat.pred (Nat.shiftLeft 1 width)) 18446744073709551615) 63
  sortRounds hi m z

open Lean Elab Command
/-- Each line stores one power-of-two packet in increasing slot order. -/
private partial def join (xs : Array Nat) (start len : Nat) : Nat :=
  if len ≤ 1 then xs[start]!
  else
    let k := len / 2
    let a := join xs start k
    let b := join xs (start+k) (len-k)
    a + (b <<< (64*k))

private def numbers (s : String) : Nat :=
  let p := ((s.splitOn " ").map String.toNat!).toArray
  join p 0 p.size

elab "#route " id:ident m:num arg:str : command => do
  let p ← IO.FS.readFile arg.getString
  let mut i := 0
  for ln in p.trimAscii.toString.splitOn "\n" do
    let [t,u] := ln.splitOn " | " | throwError "decode"
    let a := mkRawNatLit (numbers t)
    let b := mkRawNatLit (numbers u)
    let lhs := mkApp2 (mkConst ``route) (mkRawNatLit m.getNat) a
    let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) lhs b
    let pf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) b
    let name := id.getId ++ Name.mkSimple s!"case{i}"
    liftCoreM <| addDecl (.thmDecl { name := name, levelParams := [],type := ty, value := pf })
    i := i+1
  logInfo s!"checked {i} packets"
end Routing
