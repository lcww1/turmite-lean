import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLLRRRLLLL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRRRLLLL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨6,7,14,397,120,false⟩
  | .east, true => ⟨5,9,2,75,24,false⟩
  | .south, false => ⟨5,0,17,482,144,false⟩
  | .south, true => ⟨4,0,5,152,48,false⟩
  | .west, false => ⟨3,3,8,249,72,false⟩
  | .west, true => ⟨3,1,20,563,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRRRLLLL
