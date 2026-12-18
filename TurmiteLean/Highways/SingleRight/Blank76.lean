import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Replay.L76

/-! A closed blank-start theorem for the literal length-76 word. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

def row76 : Compression.Reading :=
  ⟨76,17125476,⟨(132,-158),.east⟩,.north,false,[74,67,68,75,1,74,70,69,0,1,0,73,73,75,75,0,0,75,72,74,75,0,0,72,72,74,74,74,0,0,73,73,0,0,0,0,0,0],74,72,2,0,0,68,4204,(2,-2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem recorded76 : row76.Recorded :=
  confirm row76 100 12 215168 (by decide) sr76run (by decide +kernel) (by decide +kernel)

theorem length76 :
    Highway (fun i => orbit (word 74) (17125476+i)) 4204 (2,-2) :=
  (row76.sound (by decide +kernel) recorded76).2

end TurmiteLean.Highways.SingleRight.Blank
