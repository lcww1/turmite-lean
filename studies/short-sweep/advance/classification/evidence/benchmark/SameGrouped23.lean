import Grouping
import Grouped23
import Via23x32
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open Lean Elab Command
run_cmd do
  liftCoreM do
    let eq := (← getConstInfo (Name.mkSimple "via23x32")).type
    let th := mkConst (Name.mkSimple "grouped23")
    addDecl (.thmDecl { name := Name.mkSimple "groupedIsSame", levelParams := [], type := eq, value := th })
#print axioms groupedIsSame

