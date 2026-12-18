import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLRRRLLRL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLRL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨5,11,3,105,24,false⟩
  | .east, true => ⟨5,9,12,383,120,false⟩
  | .south, false => ⟨5,4,5,166,48,false⟩
  | .south, true => ⟨5,2,15,464,144,false⟩
  | .west, false => ⟨3,3,7,245,72,false⟩
  | .west, true => ⟨3,1,18,579,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLRRRLLRL
