import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLLRL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨3,3,3,57,24,false⟩
  | .east, true => ⟨3,5,15,367,120,false⟩
  | .south, false => ⟨3,6,6,122,48,false⟩
  | .south, true => ⟨3,2,17,424,144,false⟩
  | .west, false => ⟨3,1,11,293,96,true⟩
  | .west, true => ⟨3,1,23,635,192,true⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRL
