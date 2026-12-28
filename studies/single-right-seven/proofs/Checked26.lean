import TurmiteLean.Highways.SingleRight.Finite26.Group00
import TurmiteLean.Highways.SingleRight.Finite26.Group01
import TurmiteLean.Highways.SingleRight.Finite26.Group02
import TurmiteLean.Highways.SingleRight.Finite26.Group03
import TurmiteLean.Highways.SingleRight.Finite26.Group04
import TurmiteLean.Highways.SingleRight.Finite26.Group05
import TurmiteLean.Highways.SingleRight.Finite26.Group06
import TurmiteLean.Highways.SingleRight.Finite26.Group07
import TurmiteLean.Highways.SingleRight.Finite26.Group08
import TurmiteLean.Highways.SingleRight.Finite26.Group09
import TurmiteLean.Highways.SingleRight.Finite26.Group10
import TurmiteLean.Highways.SingleRight.Finite26.Group11
import TurmiteLean.Highways.SingleRight.Finite26.Group12
import TurmiteLean.Highways.SingleRight.Finite26.Group13
import TurmiteLean.Highways.SingleRight.Finite26.Group14
import TurmiteLean.Highways.SingleRight.Finite26.Group15
import TurmiteLean.Highways.SingleRight.Finite26.Group16
import TurmiteLean.Highways.SingleRight.Finite26.Group17
import TurmiteLean.Highways.SingleRight.Finite26.Group18
import TurmiteLean.Highways.SingleRight.Finite26.Group19
import TurmiteLean.Highways.SingleRight.Finite26.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole26 srGroup26p 20 708
namespace TurmiteLean.Highways.SingleRight.Blank.Checked26
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 708 8 149457536 (by decide) srWhole26 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 24) (3907239662+i)) 1404 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked26
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked26.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked26.least
