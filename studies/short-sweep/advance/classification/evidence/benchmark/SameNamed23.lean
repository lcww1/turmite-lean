import Grouping
import Join23x32
import Via23x32
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open Lean Elab Command
run_cmd do
  liftCoreM do
    let a := (← getConstInfo (Name.mkSimple "chain32x31")).type
    let b := (← getConstInfo (Name.mkSimple "via23x32")).type
    unless a.getAppArgs[1]!.rawNatLit? == some 262144 do throwError "wrong join length"
    let p := mkSort .zero
    let eq := mkApp3 (mkConst ``Eq [.succ .zero]) p a b
    let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) p a
    addDecl (.thmDecl { name := Name.mkSimple "sameNamedBlock23", levelParams := [], type := eq, value := refl })
