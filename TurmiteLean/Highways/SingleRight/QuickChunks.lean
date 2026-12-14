import TurmiteLean.Highways.SingleRight.QuickSound
import Lean.Elab.Command
import Lean.AddDecl

/-!
# Check and join fast scalar blocks

An untrusted evaluation of the original grid machine proposes every
endpoint. Each equality is independently reduced by the kernel using
the faster machine. The block theorem checks the column guard and
propagates the original dynamics from an exact starting grid.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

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
  let goal := mkApp4 (mkConst ``Block) (mkRawNatLit m) (mkRawNatLit n) a b
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Grid) b
  let proof := pf.getD (mkAppN (mkConst ``block) #[mkRawNatLit m,mkRawNatLit n,a,b,yes,refl,yes])
  addDecl (.thmDecl { name := name, levelParams := [], type := goal, value := proof })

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
    unless z.ok do throwError "column guard at {i+size}"
    let b := gridExpr z
    -- Internal helpers keep large transient states out of Lean's library
    -- suggestion index. Each declaration still goes through addDecl.
    let label := if i == 0 && size == n then name else name ++ Name.mkSimple s!"_block{i}"
    register label m size a b
    if i > 0 then
      let joint := if i+size == n then name else name ++ Name.mkSimple s!"_upto{i+size}"
      let proof := mkAppN (mkConst ``join) #[mkRawNatLit m,mkRawNatLit i,mkRawNatLit size,
        initial,a,b,mkConst last,mkConst label]
      register joint m (i+size) initial b (some proof)
      last := joint
    else last := label
    a := b
    i := i+size
    if i % 131072 == 0 then IO.eprintln s!"{name}: {i} of {n} right turns"

/-- Each prefixed segment reads an untrusted proposal. The preceding
segment must prove the complete state at exactly this boundary. -/
private def proposal (path : String) : IO Grid := do
  let ls := (← IO.FS.readFile path).splitOn "\n"
  let [x,y,h,t,n,b] := (ls.headD "").splitOn " " | throw (IO.userError "bad header")
  let face := match h with
    | "0" => Side.north
    | "1" => Side.east
    | "2" => Side.south
    | _ => Side.west
  let rows := (ls.drop 1 |>.take n.toNat!).map fun line =>
    (line.splitOn " ").foldl (fun r w => (r <<< 60) + w.toNat!) 0
  let [lo,hi] := (rows.drop b.toNat!).take 2 | throw (IO.userError "missing focus")
  return ⟨x.toNat!,y.toInt!,face,lo,hi,(rows.take b.toNat!).reverse,rows.drop (b.toNat!+2),
          t.toNat!,true⟩

elab "#quick_part " id:ident m:num x:num path:str chunk:num n:num : command => do
  let s ← if path.getString == "" then pure (start x.getNat) else liftM (proposal path.getString)
  liftCoreM <| proveSegment id.getId m.getNat chunk.getNat n.getNat s


private structure Segment where
  m : Nat
  length : Nat
  first : Expr
  last : Expr
  proof : Expr

private def inspectSegment (id : Name) : CoreM Segment := do
  let info ← getConstInfo id
  unless info.type.isAppOfArity ``Block 4 do throwError "expected a fast block at {id}"
  let args := info.type.getAppArgs
  let some m := args[0]!.rawNatLit? | throwError "literal m required at {id}"
  let some len := args[1]!.rawNatLit? | throwError "literal length required at {id}"
  return ⟨m,len,args[2]!,args[3]!,mkConst id⟩

/-- Every join checks both grids. The final application of blank checks
the actual starting pose, zero clock and empty stacks at the given offset. -/
elab "#join_quick " id:ident stem:ident count:num off:num : command => do
  let n := count.getNat
  unless n > 0 do throwError "need a nonempty chain"
  let part (i : Nat) := Name.mkSimple (stem.getId.toString ++ toString i)
  liftCoreM do
    let mut s ← inspectSegment (part 0)
    for i in [1:n] do
      let b ← inspectSegment (part i)
      let label := id.getId ++ Name.mkSimple s!"_join{i}"
      let p := mkAppN (mkConst ``join) #[mkRawNatLit s.m, mkRawNatLit s.length,
        mkRawNatLit b.length,s.first,s.last,b.last,s.proof,b.proof]
      register label s.m (s.length+b.length) s.first b.last (some p)
      s := ⟨s.m,s.length+b.length,s.first,b.last,mkConst label⟩
    let m := mkRawNatLit s.m
    let size := mkRawNatLit s.length
    let x := mkRawNatLit off.getNat
    let lhs := mkApp3 (mkConst ``iterate) m size (mkApp (mkConst ``start) x)
    let goal := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Grid) lhs s.last
    let p := mkAppN (mkConst ``blank) #[m,size,x,s.last,s.proof]
    addDecl (.thmDecl { name := id.getId, levelParams := [], type := goal, value := p })

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
