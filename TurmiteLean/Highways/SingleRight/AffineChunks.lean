import TurmiteLean.Highways.SingleRight.AffineMachine
import Lean.Elab.Command
import Lean.AddDecl

/-!
# Kernel-checked checkpoints

The command only proposes numerals and reflexivity proofs. Each equality of
successive states must reduce definitionally in the kernel. A mistaken proposal
prevents that declaration from being accepted. No runtime oracle is used.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Affine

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

private def snapshotExpr (s : Snapshot) : Expr :=
  mkApp3 (mkConst ``Snapshot.mk) (gridExpr s.grid) (mkRawNatLit s.slope) (toExpr s.safe)

private def register (name : Name) (n : Nat) (a b : Expr) (pf : Option Expr := none) :
    CoreM Unit := do
  let t := mkConst ``Snapshot
  let lhs := mkApp2 (mkConst ``many) (mkRawNatLit n) a
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t lhs b
  let proof := pf.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) t b)
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := proof })

private def proveSegment (name : Name) (chunk n : Nat) (s : Snapshot) : CoreM Unit := do
  unless 0 < n && chunk > 0 do throwError "empty block"
  let mut z := s
  let initial := snapshotExpr z
  let mut a := initial
  let mut last := name
  let mut i := 0
  for _ in [:((n+chunk-1)/chunk)] do
    let size := min chunk (n-i)
    z := many size z
    unless z.safe && z.grid.ok do throwError "invalid checkpoint at {i+size}"
    let b := snapshotExpr z
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := if i == 0 && size == n then name else name ++ Name.mkSimple s!"_block{i}"
    register label size a b
    if i > 0 then
      let joint := if i+size == n then name else name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``chain) #[mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"

/-- Each prefixed segment reads an untrusted proposal. The preceding
segment must prove the complete state at exactly this boundary. -/
private def proposal (path : String) : IO Snapshot := do
  let ls := (← IO.FS.readFile path).splitOn "\n"
  let [x,y,h,t,s,n,b] := (ls.headD "").splitOn " " | throw (IO.userError "bad header")
  let face := match h with
    | "0" => Side.north
    | "1" => Side.east
    | "2" => Side.south
    | _ => Side.west
  let rows := (ls.drop 1 |>.take n.toNat!).map fun line =>
    (line.splitOn " ").foldl (fun r w => (r <<< 60) + w.toNat!) 0
  let [lo,hi] := (rows.drop b.toNat!).take 2 | throw (IO.userError "missing focus")
  return ⟨⟨x.toNat!,y.toInt!,face,lo,hi,(rows.take b.toNat!).reverse,rows.drop (b.toNat!+2),
          t.toNat!,true⟩,s.toNat!,true⟩

elab "#affine_part " id:ident path:str chunk:num n:num : command => do
  let s ← if path.getString == "" then pure (origin 736) else liftM (proposal path.getString)
  liftCoreM <| proveSegment id.getId chunk.getNat n.getNat s

end TurmiteLean.Highways.SingleRight.KernelMachine.Affine
