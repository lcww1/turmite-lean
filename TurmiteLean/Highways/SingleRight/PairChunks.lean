import TurmiteLean.Highways.SingleRight.PairMachine
import Lean.Elab.Command
import Lean.AddDecl

/-!
# Kernel-checked checkpoints

The command only proposes numerals and reflexivity proofs. Each equality of
successive states must reduce definitionally in the kernel. A mistaken proposal
prevents that declaration from being accepted. No runtime oracle is used.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

open Lean Elab Command

private def rowsExpr (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

private def gridExpr (s : Grid) : Expr :=
  let h := match s.h with
    | .north => ``Side.north
    | .south => ``Side.south
    | .east => ``Side.east
    | .west => ``Side.west
  let y := match s.y with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  mkAppN (mkConst ``Grid.mk) #[mkRawNatLit s.x, y, mkConst h, mkRawNatLit s.low,
    mkRawNatLit s.high, rowsExpr s.below, rowsExpr s.above, mkRawNatLit s.clock, toExpr s.ok]

private def snapshotExpr (s : Pair) : Expr :=
  mkApp3 (mkConst ``Pair.mk) (gridExpr s.lo) (gridExpr s.hi) (toExpr s.agree)

private def register (name : Name) (m k n : Nat) (a b : Expr) (pf : Option Expr := none) :
    CoreM Unit := do
  let t := mkConst ``Pair
  let lhs := mkApp4 (mkConst ``many) (mkRawNatLit m) (mkRawNatLit k) (mkRawNatLit n) a
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t lhs b
  let proof := pf.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) t b)
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })

/-- Check a segment starting from a proposed pair. The final join verifies its start. -/
def proveSegment (name : Name) (m k chunk n : Nat) (s : Pair) : CoreM Unit := do
  unless 0 < n && chunk > 0 do throwError "empty block"
  let mut z := s
  let initial := snapshotExpr z
  let mut a := initial
  let mut last := name
  let mut i := 0
  for _ in [:((n+chunk-1)/chunk)] do
    let size := min chunk (n-i)
    z := many m k size z
    unless z.agree && z.lo.ok && z.hi.ok do throwError "invalid checkpoint at {i+size}"
    let b := snapshotExpr z
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := if i == 0 && size == n then name else name ++ Name.mkSimple s!"_block{i}"
    register label m k size a b
    if i > 0 then
      let joint := if i+size == n then name else name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``chain) #[mkRawNatLit m,mkRawNatLit k,mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint m k (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"

elab "#interval_part " id:ident lo:num hi:num off:num skip:num chunk:num n:num : command => do
  let s := many lo.getNat hi.getNat skip.getNat (origin off.getNat)
  liftCoreM <| proveSegment id.getId lo.getNat hi.getNat chunk.getNat n.getNat s

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval
