import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLRRRRRLLLR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRRRRLLLR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨4,3,3,81,24,false⟩
  | .east, true => ⟨4,7,14,407,120,false⟩
  | .south, false => ⟨5,10,16,522,144,false⟩
  | .south, true => ⟨4,8,6,180,48,false⟩
  | .west, false => ⟨4,3,9,241,72,false⟩
  | .west, true => ⟨4,1,18,579,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLRRRRRLLLR
