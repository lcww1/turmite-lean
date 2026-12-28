import TurmiteLean.Highways.SingleRight.Finite52.Group00
import TurmiteLean.Highways.SingleRight.Finite52.Group01
import TurmiteLean.Highways.SingleRight.Finite52.Group02
import TurmiteLean.Highways.SingleRight.Finite52.Group03
import TurmiteLean.Highways.SingleRight.Finite52.Group04
import TurmiteLean.Highways.SingleRight.Finite52.Group05
import TurmiteLean.Highways.SingleRight.Finite52.Group06
import TurmiteLean.Highways.SingleRight.Finite52.Group07
import TurmiteLean.Highways.SingleRight.Finite52.Group08
import TurmiteLean.Highways.SingleRight.Finite52.Group09
import TurmiteLean.Highways.SingleRight.Finite52.Group10
import TurmiteLean.Highways.SingleRight.Finite52.Group11
import TurmiteLean.Highways.SingleRight.Finite52.Group12
import TurmiteLean.Highways.SingleRight.Finite52.Group13
import TurmiteLean.Highways.SingleRight.Finite52.Group14
import TurmiteLean.Highways.SingleRight.Finite52.Group15
import TurmiteLean.Highways.SingleRight.Finite52.Group16
import TurmiteLean.Highways.SingleRight.Finite52.Group17
import TurmiteLean.Highways.SingleRight.Finite52.Group18
import TurmiteLean.Highways.SingleRight.Finite52.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole52 srGroup52p 19 760
namespace TurmiteLean.Highways.SingleRight.Blank.Checked52
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 760 63 147938688 (by decide) srWhole52 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 50) (7738725493+i)) 2860 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked52
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked52.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked52.least
