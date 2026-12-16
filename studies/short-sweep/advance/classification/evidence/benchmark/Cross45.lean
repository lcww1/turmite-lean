import Q45x4096
import Q45x8192
import R45x4096
import R45x8192
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open Lean Elab Command TurmiteLean.Highways.SingleRight.KernelMachine

private def checkGrid (id : Name) (a b : Expr) : CoreM Unit := do
  let t := mkConst ``Grid
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) t a b
  let pf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) t a
  addDecl (.thmDecl { name := id, levelParams := [], type := eq, value := pf })

run_cmd do
  liftCoreM do
    let ref := (← getConstInfo (Name.mkSimple "quick45x4096")).type.getAppArgs
    for c in [4096,8192] do
      let q := (← getConstInfo (Name.mkSimple s!"quick45x{c}")).type.getAppArgs
      let r := (← getConstInfo (Name.mkSimple s!"roll45x{c}" ++ Name.mkSimple "_tail")).type
      let it := r.getAppArgs[1]!.getAppArgs
      unless it[0]!.rawNatLit? == some 43 && it[1]!.rawNatLit? == some 65536 &&
             q[0]!.rawNatLit? == some 43 && q[1]!.rawNatLit? == some 65536 do
        throwError "wrong word or block length"
      checkGrid (Name.mkSimple s!"startQuick45x{c}") ref[2]! q[2]!
      checkGrid (Name.mkSimple s!"endQuick45x{c}") ref[3]! q[3]!
      checkGrid (Name.mkSimple s!"startRolling45x{c}") ref[2]! it[2]!
      checkGrid (Name.mkSimple s!"endRolling45x{c}") ref[3]! r.appArg!
