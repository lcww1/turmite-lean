import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLRLLLRRLRR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRLLLRRLRR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨4,1,3,91,24,false⟩
  | .east, true => ⟨4,5,14,501,120,false⟩
  | .south, false => ⟨4,6,6,200,48,false⟩
  | .south, true => ⟨4,2,16,582,144,false⟩
  | .west, false => ⟨6,7,19,711,168,false⟩
  | .west, true => ⟨5,7,8,301,72,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRLLLRRLRR
