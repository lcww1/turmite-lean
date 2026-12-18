import TurmiteLean.Highways.SingleRight.FiniteChunks

/-!
# Join a long list of independently checked scalar segments

Read the *types* of the segment theorems. Supply all parameters of
KernelMachine.chain explicitly, avoiding inference over millions of
digits. No state comparison in this command can authorise a join.
The kernel itself must identify the two full grids at every boundary.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Batch

open Lean Elab Command

private structure Segment where
  m : Nat
  length : Nat
  first : Expr
  last : Expr
  proof : Expr

private def inspectSegment (id : Name) : CoreM Segment := do
  let info ← getConstInfo id
  let eq := info.type
  unless eq.isAppOfArity ``Eq 3 do throwError "expected an equality at {id}"
  let it := eq.getAppArgs[1]!
  unless it.isAppOfArity ``iterate 3 do throwError "expected a scalar iteration at {id}"
  let args := it.getAppArgs
  let some m := args[0]!.rawNatLit? | throwError "literal m required at {id}"
  let some len := args[1]!.rawNatLit? | throwError "literal length required at {id}"
  return ⟨m,len,args[2]!,eq.appArg!,mkConst id⟩

private def joinProof (name : Name) (a b : Segment) : CoreM Segment := do
  unless a.m == b.m do throwError "different rule parameters"
  let n := a.length + b.length
  let t := mkApp3 (mkConst ``iterate) (mkRawNatLit a.m) (mkRawNatLit n) a.first
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Grid) t b.last
  let p := mkAppN (mkConst ``chain) #[mkRawNatLit a.m, mkRawNatLit a.length,
    mkRawNatLit b.length,a.first,a.last,b.last,a.proof,b.proof]
  addDecl (.thmDecl { name := name, levelParams := [], type := eq, value := p })
  return ⟨a.m,n,a.first,b.last,mkConst name⟩

elab "#join_finite " id:ident stem:ident count:num : command => do
  let n := count.getNat
  unless n ≥ 2 do throwError "need at least two parts"
  let part (i : Nat) := Name.mkSimple (stem.getId.toString ++ toString i)
  liftCoreM do
    let mut s ← inspectSegment (part 0)
    for i in [1:n] do
      let label := if i+1 == n then id.getId else id.getId ++ Name.mkSimple s!"_join{i}"
      s ← joinProof label s (← inspectSegment (part i))

end TurmiteLean.Highways.SingleRight.KernelMachine.Batch
