import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Replay.L107

/-! A closed blank-start theorem for the literal length-107 word. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

def row107 : Compression.Reading :=
  ⟨107,52993599,⟨(-128,15),.south⟩,.east,false,[105,106,0,101,103,105,2,1,102,103,0,104,104,106,106,0,0,106,103,105,106,0,0,103,103,105,105,105,0,0,104,104,0,0,0,0,0,0],105,1,101,0,102,0,5940,(-2,-2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem recorded107 : row107.Recorded :=
  confirm row107 144 122 478208 (by decide) sr107run (by decide +kernel) (by decide +kernel)

theorem length107 :
    Highway (fun i => orbit (word 105) (52993599+i)) 5940 (-2,-2) :=
  (row107.sound (by decide +kernel) recorded107).2

end TurmiteLean.Highways.SingleRight.Blank
