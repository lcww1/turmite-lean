import TurmiteLean.Highways.SingleRight.Finite43.Group00
import TurmiteLean.Highways.SingleRight.Finite43.Group01
import TurmiteLean.Highways.SingleRight.Finite43.Group02
import TurmiteLean.Highways.SingleRight.Finite43.Group03
import TurmiteLean.Highways.SingleRight.Finite43.Group04
import TurmiteLean.Highways.SingleRight.Finite43.Group05
import TurmiteLean.Highways.SingleRight.Finite43.Group06
import TurmiteLean.Highways.SingleRight.Finite43.Group07
import TurmiteLean.Highways.SingleRight.Finite43.Group08
import TurmiteLean.Highways.SingleRight.Finite43.Group09
import TurmiteLean.Highways.SingleRight.Finite43.Group10
import TurmiteLean.Highways.SingleRight.Finite43.Group11
import TurmiteLean.Highways.SingleRight.Finite43.Group12
import TurmiteLean.Highways.SingleRight.Finite43.Group13
import TurmiteLean.Highways.SingleRight.Finite43.Group14
import TurmiteLean.Highways.SingleRight.Finite43.Group15
import TurmiteLean.Highways.SingleRight.Finite43.Group16
import TurmiteLean.Highways.SingleRight.Finite43.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole43 srGroup43p 17 834
namespace TurmiteLean.Highways.SingleRight.Blank.Checked43
open KernelMachine
theorem recorded : reading.Recorded :=
  Horizontal.confirm reading 834 156 127684608 (by decide) srWhole43 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 41) (5525001557+i)) 2356 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked43
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked43.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked43.least
