import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLRRRLLLL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLLL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨5,5,15,471,120,false⟩
  | .east, true => ⟨4,3,3,81,24,false⟩
  | .south, false => ⟨5,6,18,564,144,false⟩
  | .south, true => ⟨4,2,6,182,48,false⟩
  | .west, false => ⟨4,3,20,639,168,false⟩
  | .west, true => ⟨3,1,9,273,72,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLLL
