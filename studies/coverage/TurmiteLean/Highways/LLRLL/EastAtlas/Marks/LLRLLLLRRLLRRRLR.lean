import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLRRLLRRRLR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRLLRRRLR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨6,5,15,499,120,false⟩
  | .east, true => ⟨5,7,3,121,24,false⟩
  | .south, false => ⟨5,4,6,208,48,false⟩
  | .south, true => ⟨5,2,18,606,144,false⟩
  | .west, false => ⟨5,3,21,735,168,false⟩
  | .west, true => ⟨4,1,9,293,72,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRLLRRRLR
