import TurmiteLean.Highways.SingleRight.Finite20.Group00
import TurmiteLean.Highways.SingleRight.Finite20.Group01
import TurmiteLean.Highways.SingleRight.Finite20.Group02
import TurmiteLean.Highways.SingleRight.Finite20.Group03
import TurmiteLean.Highways.SingleRight.Finite20.Group04
import TurmiteLean.Highways.SingleRight.Finite20.Group05
import TurmiteLean.Highways.SingleRight.Finite20.Group06
import TurmiteLean.Highways.SingleRight.Finite20.Group07
import TurmiteLean.Highways.SingleRight.Finite20.Group08
import TurmiteLean.Highways.SingleRight.Finite20.Group09
import TurmiteLean.Highways.SingleRight.Finite20.Group10
import TurmiteLean.Highways.SingleRight.Finite20.Group11
import TurmiteLean.Highways.SingleRight.Finite20.Group12
import TurmiteLean.Highways.SingleRight.Finite20.Group13
import TurmiteLean.Highways.SingleRight.Finite20.Group14
import TurmiteLean.Highways.SingleRight.Finite20.Group15
import TurmiteLean.Highways.SingleRight.Finite20.Group16
import TurmiteLean.Highways.SingleRight.Finite20.Group17
import TurmiteLean.Highways.SingleRight.Finite20.Group18
import TurmiteLean.Highways.SingleRight.Finite20.Group19
import TurmiteLean.Highways.SingleRight.Finite20.Group20
import TurmiteLean.Highways.SingleRight.Finite20.Group21
import TurmiteLean.Highways.SingleRight.Finite20.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole20 srGroup20p 22 804
namespace TurmiteLean.Highways.SingleRight.Blank.Checked20
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 804 9 165528320 (by decide) srWhole20 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 18) (3328326738+i)) 1068 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked20
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked20.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked20.least
