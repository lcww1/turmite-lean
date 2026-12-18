import TurmiteLean.Highways.SingleRight.KernelMachine
import Lean.Elab.Command
import Lean.AddDecl

/-!
# Kernel-checked checkpoints

The command only proposes numerals and reflexivity proofs. Each equality of
successive states must reduce definitionally in the kernel. A mistaken proposal
prevents that declaration from being accepted. No runtime oracle is used.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

theorem chain {m i j : Nat} {a b c : Grid} (p : iterate m i a = b)
    (q : iterate m j b = c) : iterate m (i+j) a = c := by
  subst b c
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact @ih (advance m a)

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

private def register (name : Name) (m n : Nat) (a b : Expr) (pf : Option Expr := none) :
    CoreM Unit := do
  let t := mkConst ``Grid
  let lhs := mkApp3 (mkConst ``iterate) (mkRawNatLit m) (mkRawNatLit n) a
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t lhs b
  let proof := pf.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) t b)
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })

private def proveSegment (name : Name) (m chunk n : Nat) (s : Grid) : CoreM Unit := do
  unless 0 < n && chunk > 0 do throwError "empty block"
  let mut z := s
  let initial := gridExpr z
  let mut a := initial
  let mut last := name
  let mut i := 0
  for _ in [:((n+chunk-1)/chunk)] do
    let size := min chunk (n-i)
    z := iterate m size z
    let b := gridExpr z
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := if i == 0 && size == n then name else name ++ Name.mkSimple s!"_block{i}"
    register label m size a b
    if i > 0 then
      let joint := if i+size == n then name else name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``chain) #[mkRawNatLit m,mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint m (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"

/-- The preliminary computation proposes a starting grid. The joining proof
must identify this grid with the proved endpoint of the preceding segment. -/
elab "#blank_from " id:ident m:num x:num skip:num chunk:num n:num : command => do
  let s := iterate m.getNat skip.getNat (start x.getNat)
  liftCoreM <| proveSegment id.getId m.getNat chunk.getNat n.getNat s

elab "#blank_segment " id:ident m:num x:num chunk:num n:num : command => do
  liftCoreM <| proveSegment (id.getId) m.getNat chunk.getNat n.getNat (start x.getNat)

end TurmiteLean.Highways.SingleRight.KernelMachine
