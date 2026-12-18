import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLRRRLLLR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLLR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨5,5,15,423,120,false⟩
  | .east, true => ⟨4,5,3,61,24,false⟩
  | .south, false => ⟨5,6,18,516,144,false⟩
  | .south, true => ⟨4,2,6,142,48,false⟩
  | .west, false => ⟨4,3,20,591,168,false⟩
  | .west, true => ⟨3,1,9,233,72,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLLR
