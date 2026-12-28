import TurmiteLean.Highways.SingleRight.Finite31.Group00
import TurmiteLean.Highways.SingleRight.Finite31.Group01
import TurmiteLean.Highways.SingleRight.Finite31.Group02
import TurmiteLean.Highways.SingleRight.Finite31.Group03
import TurmiteLean.Highways.SingleRight.Finite31.Group04
import TurmiteLean.Highways.SingleRight.Finite31.Group05
import TurmiteLean.Highways.SingleRight.Finite31.Group06
import TurmiteLean.Highways.SingleRight.Finite31.Group07
import TurmiteLean.Highways.SingleRight.Finite31.Group08
import TurmiteLean.Highways.SingleRight.Finite31.Group09
import TurmiteLean.Highways.SingleRight.Finite31.Group10
import TurmiteLean.Highways.SingleRight.Finite31.Group11
import TurmiteLean.Highways.SingleRight.Finite31.Group12
import TurmiteLean.Highways.SingleRight.Finite31.Group13
import TurmiteLean.Highways.SingleRight.Finite31.Group14
import TurmiteLean.Highways.SingleRight.Finite31.Group15
import TurmiteLean.Highways.SingleRight.Finite31.Group16
import TurmiteLean.Highways.SingleRight.Finite31.Group17
import TurmiteLean.Highways.SingleRight.Finite31.Group18
import TurmiteLean.Highways.SingleRight.Finite31.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole31 srGroup31p 19 898
namespace TurmiteLean.Highways.SingleRight.Blank.Checked31
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 898 105 143190400 (by decide) srWhole31 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 29) (4465046678+i)) 1684 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked31
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked31.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked31.least
