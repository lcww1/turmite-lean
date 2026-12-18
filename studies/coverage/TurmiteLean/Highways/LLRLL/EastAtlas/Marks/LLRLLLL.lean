import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨5,3,13,481,120,false⟩
  | .east, true => ⟨4,5,3,99,24,false⟩
  | .south, false => ⟨5,4,16,590,144,false⟩
  | .south, true => ⟨4,2,5,180,48,false⟩
  | .west, false => ⟨5,3,8,269,72,false⟩
  | .west, true => ⟨5,3,19,711,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLL
