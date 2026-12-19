import TurmiteLean.Highways.LLRLL.EastAtlas.Records
import TurmiteLean.Highways.LLRLL.EastAtlas.Cases.LLRLLLLLLRLLRRLL

namespace TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRLLRRLL

set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

def mark : RecordSide → Bool → FirstCut
  | .east, false => ⟨4,-1,3,37,24,false⟩
  | .east, true => ⟨4,-1,15,435,120,false⟩
  | .south, false => ⟨4,6,6,150,48,false⟩
  | .south, true => ⟨4,2,18,544,144,false⟩
  | .west, false => ⟨4,3,21,641,168,false⟩
  | .west, true => ⟨3,1,9,215,72,false⟩
theorem records (s : RecordSide) (odd : Bool) : (mark s odd).check circuit s odd=true := by
  cases s <;> cases odd <;> decide +kernel

theorem tiles : tilesOK circuit=true := by decide +kernel

end TurmiteLean.Highways.LLRLL.EastAtlas.LLRLLLLLLRLLRRLL
