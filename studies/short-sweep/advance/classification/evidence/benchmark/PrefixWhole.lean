import Prefix23x0
import Prefix23x1
import Prefix23x2
import Prefix23x3
import Prefix23x4
import Prefix23x5
import Prefix23x6
import Prefix23x7
set_option maxHeartbeats 0
set_option maxRecDepth 200000
#join_quick fromBlank p23x 8 1368
#join_quick fromNamed v23x 8 1368
open Lean Elab Command
run_cmd do
  liftCoreM do
    let eq := (← getConstInfo (Name.mkSimple "fromBlank")).type
    let th := mkConst (Name.mkSimple "fromNamed")
    addDecl (.thmDecl { name := Name.mkSimple "namedIsSame", levelParams := [], type := eq, value := th })
#print axioms namedIsSame
