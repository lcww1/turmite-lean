import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLLRRLR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRRLR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨3,3,13,241,120,false⟩
  | .east, true => ⟨2,5,3,51,24,false⟩
  | .south, false => ⟨3,6,16,306,144,false⟩
  | .south, true => ⟨2,2,5,84,48,false⟩
  | .west, false => ⟨3,3,8,141,72,false⟩
  | .west, true => ⟨3,3,19,359,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRRLR
