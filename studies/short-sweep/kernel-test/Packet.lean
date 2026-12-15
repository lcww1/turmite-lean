import Routing
/-! Concrete packet validator. A kernel equality here states that a specified
finite packet passes the Boolean checks. No formal soundness theorem is assumed. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Packet

def B : Nat := 18446744073709551615
def field (o a shift mask : Nat) := Nat.land (Nat.shiftRight a shift) (Nat.mul o mask)
def checkLim (o a lim : Nat) : Bool :=
  Nat.beq (field o (Nat.sub (Nat.mul o (128+lim)) a) 7 1) o
def guarded (o x : Nat) : Bool :=
  Nat.beq (field o (Nat.sub (Nat.shiftLeft o 13) x) 13 1) 0 &&
  Nat.beq (field o (Nat.add x o) 13 1) 0

def side (o input base d rank q m side offset : Nat) : Nat × Bool :=
  let old := field o input (34+side*6) 63
  let ix := field o (Nat.sub (Nat.mul o (4+side)) d) 0 3
  let early := field o (Nat.sub (Nat.add (Nat.mul o 3) rank) ix) 2 1
  let eq := Nat.sub o (field o (Nat.add (Nat.mul o 3)
                          (field o (Nat.sub (Nat.add (Nat.mul o 4) rank) ix) 0 3)) 2 1)
  let shifted := Nat.sub (Nat.add old (Nat.shiftLeft o 7)) (Nat.add q early)
  let ok := checkLim o old (Nat.succ m) && Nat.beq (field o shifted 7 1) o &&
            Nat.beq (Nat.land (Nat.xor q old) (Nat.mul eq 63)) 0
  let final := Nat.add (field o shifted 0 127) (Nat.mul eq (Nat.succ m))
  let record := Nat.add base (Nat.add (Nat.shiftLeft (Nat.mul o offset) 32)
                   (Nat.add (Nat.shiftLeft old 8) final))
  (record,ok)

def stack (width a b : Nat) := Nat.add a (Nat.shiftLeft b width)
def continuity (log xs : Nat) : Bool :=
  let z := Routing.route log xs
  let width := Nat.shiftLeft 64 log
  let o := Nat.div (Nat.pred (Nat.shiftLeft 1 width)) B
  let prev := Nat.add 128 (Nat.shiftLeft z 64)
  let req := Nat.sub o (field o prev 7 1)
  Nat.beq (field o prev 0 255) (field o z 8 255) &&
  Nat.beq (Nat.land (Nat.shiftRight (Nat.xor prev z) 32) (Nat.mul req 2147483647)) 0 &&
  Nat.beq (Nat.land (Nat.shiftRight z (Nat.sub width 64)) 255) 128

def validate (m log start stop moves tape edges : Nat) : Bool :=
  let n := Nat.shiftLeft 1 log
  let width := Nat.mul n 64
  let hi := Nat.shiftLeft 1 width
  let o := Nat.div (Nat.pred hi) B
  let count := Nat.div (Nat.sub (Nat.mul n hi) (Nat.shiftLeft o 64)) B
  let a := field o tape 0 67108863
  let win := field o tape 26 3
  let q := field o tape 28 63
  let hnext := field o (Nat.add win (Nat.mul o 3)) 0 3
  let d := field o (Nat.add (Nat.land start 3) (Nat.shiftLeft hnext 64)) 0 3
  let rank := field o (Nat.sub (Nat.add (Nat.mul o 4) win) d) 0 3
  let clock := Nat.mod (Nat.add o (Nat.add rank (Nat.shiftLeft q 2))) B
  let dx := Nat.xor o (field o (Nat.add win o) 1 1)
  let dy := Nat.xor o (field o win 1 1)
  let nxt := Nat.sub (Nat.add a (Nat.add (Nat.shiftLeft dx 1) (Nat.shiftLeft dy 14))) (Nat.mul o 8193)
  let fromStart := Nat.add (Nat.shiftRight start 2) (Nat.shiftLeft nxt 64)
  let throughEnd := Nat.add a (Nat.shiftLeft (Nat.shiftRight stop 2) width)
  let base := Nat.add (Nat.shiftLeft a 32) (Nat.shiftLeft (Nat.add count o) 16)
  let p0 := side o tape base d rank q m 0 8193
  let p1 := side o tape base d rank q m 1 8192
  let p2 := side o tape base d rank q m 2 0
  let p3 := side o tape base d rank q m 3 1
  let w2 := Nat.shiftLeft width 1
  let o2 := stack width o o
  let addresses := Nat.shiftLeft (field o2 edges 32 2147483647) 32
  let initial := field o2 edges 8 63
  let final := field o2 edges 0 63
  let starts := Nat.add addresses (Nat.add (Nat.mul o2 32768) initial)
  let ends := Nat.add addresses (Nat.add (Nat.mul o2 4294901888) (Nat.shiftLeft final 8))
  let trace := stack w2 (stack width p0.1 p1.1) (stack width p2.1 p3.1)
  Nat.ble m 62 && Nat.ble log 15 && Nat.ble start 268435455 && Nat.ble stop 268435455 &&
  Nat.beq (field o tape 0 288230376151711743) tape &&
  Nat.beq (Nat.add addresses (Nat.add (Nat.shiftLeft initial 8) final)) edges &&
  checkLim o2 initial (Nat.succ m) && checkLim o2 final (Nat.succ m) &&
  guarded o (field o a 0 8191) && guarded o (field o a 13 8191) &&
  Nat.beq fromStart throughEnd &&
  Nat.beq (Nat.shiftRight hnext (Nat.sub width 64)) (Nat.land stop 3) &&
  Nat.beq clock moves && p0.2 && p1.2 && p2.2 && p3.2 &&
  continuity (Nat.add log 3) (stack (Nat.shiftLeft w2 1) trace (stack w2 starts ends))

open Lean Elab Command
private partial def join (xs : Array Nat) (start len : Nat) : Nat :=
  if len ≤ 1 then xs[start]!
  else
    let k := len / 2
    let a := join xs start k
    let b := join xs (start+k) (len-k)
    a + (b <<< (64*k))

elab "#packet " id:ident m:num lg:num arg:str : command => do
  let p ← IO.FS.readFile arg.getString
  let l := 1 <<< lg.getNat
  let mut i := 0
  for ln in p.trimAscii.toString.splitOn "\n" do
    let xs := ((ln.splitOn " ").map String.toNat!).toArray
    unless xs.size == 3+3*l do throwError "size"
    let nums := #[m.getNat,lg.getNat,xs[0]!,xs[1]!,xs[2]!,join xs 3 l,join xs (3+l) (2*l)]
    let lhs := mkAppN (mkConst ``validate) (nums.map mkRawNatLit)
    let b := if id.getId == `reject then mkConst ``Bool.false else mkConst ``Bool.true
    let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) lhs b
    let pf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) b
    let name := id.getId ++ Name.mkSimple s!"case{i}"
    liftCoreM <| addDecl (.thmDecl { name := name, levelParams := [],type := ty, value := pf })
    i := i+1
  logInfo s!"checked {i} packets"

end Packet
