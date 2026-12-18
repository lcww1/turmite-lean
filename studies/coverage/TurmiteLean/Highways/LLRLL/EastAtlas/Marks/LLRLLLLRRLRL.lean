import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLRRLRL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRLRL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨4,7,3,81,24,false⟩
  | .east, true => ⟨4,5,14,323,120,false⟩
  | .south, false => ⟨4,6,17,402,144,false⟩
  | .south, true => ⟨3,2,5,128,48,false⟩
  | .west, false => ⟨3,3,8,209,72,false⟩
  | .west, true => ⟨3,1,19,459,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRLRL
