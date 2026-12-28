import TurmiteLean.Highways.SingleRight.Finite51.Group00
import TurmiteLean.Highways.SingleRight.Finite51.Group01
import TurmiteLean.Highways.SingleRight.Finite51.Group02
import TurmiteLean.Highways.SingleRight.Finite51.Group03
import TurmiteLean.Highways.SingleRight.Finite51.Group04
import TurmiteLean.Highways.SingleRight.Finite51.Group05
import TurmiteLean.Highways.SingleRight.Finite51.Group06
import TurmiteLean.Highways.SingleRight.Finite51.Group07
import TurmiteLean.Highways.SingleRight.Finite51.Group08
import TurmiteLean.Highways.SingleRight.Finite51.Group09
import TurmiteLean.Highways.SingleRight.Finite51.Group10
import TurmiteLean.Highways.SingleRight.Finite51.Group11
import TurmiteLean.Highways.SingleRight.Finite51.Group12
import TurmiteLean.Highways.SingleRight.Finite51.Group13
import TurmiteLean.Highways.SingleRight.Finite51.Group14
import TurmiteLean.Highways.SingleRight.Finite51.Group15
import TurmiteLean.Highways.SingleRight.Finite51.Group16
import TurmiteLean.Highways.SingleRight.Finite51.Group17
import TurmiteLean.Highways.SingleRight.Finite51.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole51 srGroup51p 18 787
namespace TurmiteLean.Highways.SingleRight.Blank.Checked51
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 787 101 137372160 (by decide) srWhole51 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 49) (7049711375+i)) 2804 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked51
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked51.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked51.least
