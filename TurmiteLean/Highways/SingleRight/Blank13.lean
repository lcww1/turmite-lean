import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Replay.L13

/-! A closed blank-start theorem for the literal length-13 word. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

def row13 : Compression.Reading :=
  ⟨13,250768,⟨(34,-58),.east⟩,.north,false,[11,6,7,7,9,11,9,8,8,9,0,10,10,12,0,1,0,12,9,11,0,1,0,9,9,11,11,11,0,0,10,10,0,0,0,0,0,0],10,1,0,1,8,7,676,(2,-2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem recorded13 : row13.Recorded :=
  confirm row13 40 10 17920 (by decide) sr13run (by decide +kernel) (by decide +kernel)

theorem length13 :
    Highway (fun i => orbit (word 11) (250768+i)) 676 (2,-2) :=
  (row13.sound (by decide +kernel) recorded13).2

end TurmiteLean.Highways.SingleRight.Blank
