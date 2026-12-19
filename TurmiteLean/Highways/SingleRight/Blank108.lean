import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Replay.L108

/-! A closed blank-start theorem for the literal length-108 word. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

def row108 : Compression.Reading :=
  ⟨108,53489275,⟨(-128,15),.south⟩,.east,false,[106,107,0,102,104,106,2,1,103,104,0,105,105,107,107,0,0,107,104,106,107,0,0,104,104,106,106,106,0,0,105,105,0,0,0,0,0,0],106,1,102,0,103,0,5996,(-2,-2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem recorded108 : row108.Recorded :=
  confirm row108 144 122 478208 (by decide) sr108run (by decide +kernel) (by decide +kernel)

theorem length108 :
    Highway (fun i => orbit (word 106) (53489275+i)) 5996 (-2,-2) :=
  (row108.sound (by decide +kernel) recorded108).2

end TurmiteLean.Highways.SingleRight.Blank
