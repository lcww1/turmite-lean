import TurmiteLean.Highways.SingleRight.Finite24.Group00
import TurmiteLean.Highways.SingleRight.Finite24.Group01
import TurmiteLean.Highways.SingleRight.Finite24.Group02
import TurmiteLean.Highways.SingleRight.Finite24.Group03
import TurmiteLean.Highways.SingleRight.Finite24.Group04
import TurmiteLean.Highways.SingleRight.Finite24.Group05
import TurmiteLean.Highways.SingleRight.Finite24.Group06
import TurmiteLean.Highways.SingleRight.Finite24.Group07
import TurmiteLean.Highways.SingleRight.Finite24.Group08
import TurmiteLean.Highways.SingleRight.Finite24.Group09
import TurmiteLean.Highways.SingleRight.Finite24.Group10
import TurmiteLean.Highways.SingleRight.Finite24.Group11
import TurmiteLean.Highways.SingleRight.Finite24.Group12
import TurmiteLean.Highways.SingleRight.Finite24.Group13
import TurmiteLean.Highways.SingleRight.Finite24.Group14
import TurmiteLean.Highways.SingleRight.Finite24.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole24 srGroup24p 15 765
namespace TurmiteLean.Highways.SingleRight.Blank.Checked24
open KernelMachine
theorem recorded : reading.Recorded :=
  Horizontal.confirm reading 765 33 112745472 (by decide) srWhole24 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 22) (2722648391+i)) 1292 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked24
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked24.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked24.least
