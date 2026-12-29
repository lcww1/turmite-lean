import TurmiteLean.Highways.SingleRight.Finite39.Group00
import TurmiteLean.Highways.SingleRight.Finite39.Group01
import TurmiteLean.Highways.SingleRight.Finite39.Group02
import TurmiteLean.Highways.SingleRight.Finite39.Group03
import TurmiteLean.Highways.SingleRight.Finite39.Group04
import TurmiteLean.Highways.SingleRight.Finite39.Group05
import TurmiteLean.Highways.SingleRight.Finite39.Group06
import TurmiteLean.Highways.SingleRight.Finite39.Group07
import TurmiteLean.Highways.SingleRight.Finite39.Group08
import TurmiteLean.Highways.SingleRight.Finite39.Group09
import TurmiteLean.Highways.SingleRight.Finite39.Group10
import TurmiteLean.Highways.SingleRight.Finite39.Group11
import TurmiteLean.Highways.SingleRight.Finite39.Group12
import TurmiteLean.Highways.SingleRight.Finite39.Group13
import TurmiteLean.Highways.SingleRight.Finite39.Group14
import TurmiteLean.Highways.SingleRight.Finite39.Group15
import TurmiteLean.Highways.SingleRight.Finite39.Group16
import TurmiteLean.Highways.SingleRight.Finite39.Group17
import TurmiteLean.Highways.SingleRight.Finite39.Group18
import TurmiteLean.Highways.SingleRight.Finite39.Group19
import TurmiteLean.Highways.SingleRight.Finite39.Group20
import TurmiteLean.Highways.SingleRight.Finite39.Entrance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_quick srWhole39 srGroup39p 21 847
namespace TurmiteLean.Highways.SingleRight.Blank.Checked39
open KernelMachine
theorem recorded : reading.Recorded :=
  confirm reading 847 108 158641408 (by decide) srWhole39 grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word 37) (6222103544+i)) 2132 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2
end TurmiteLean.Highways.SingleRight.Blank.Checked39
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked39.recorded
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked39.least
