import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLLRLLRRLR

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRLLRRLR

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨4,3,13,345,120,false⟩
  | .east, true => ⟨3,9,3,83,24,false⟩
  | .south, false => ⟨4,6,16,450,144,false⟩
  | .south, true => ⟨3,2,5,116,48,false⟩
  | .west, false => ⟨4,3,8,197,72,false⟩
  | .west, true => ⟨4,3,19,527,168,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRLLRRLR
