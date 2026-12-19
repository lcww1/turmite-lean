import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 0 of LRLLLRRLLRLLLRLL. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage0
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLRRLLRLLLRLL.entry,0,[(0,-2),(0,-1),(0,0),(1,-2),(1,-1),(1,0),(2,-1),(2,0)]⟩

theorem valid : basin.Valid := ⟨LRLLLRRLLRLLLRLL.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.right,.right,.left,.right,.left],by decide⟩,324⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrivals : List Arrival := [arrival0]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage0
