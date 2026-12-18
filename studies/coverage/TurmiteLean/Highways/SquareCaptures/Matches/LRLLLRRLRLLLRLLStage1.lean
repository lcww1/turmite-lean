import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 1 of LRLLLRRLRLLLRLL. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLRLLStage1
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLRRLRLLLRLL.entry,1,[(-3,-1),(-3,0),(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-2,3),(-1,-3),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),(1,-3),(1,-2),(1,-1),(1,0),(1,1),(1,2),(1,3),(2,-3),(2,-2),(2,-1),(2,0),(2,1),(2,2),(3,-2),(3,-1),(3,0),(3,1)]⟩

theorem valid : basin.Valid := ⟨LRLLLRRLRLLLRLL.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.left],by decide⟩,974⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrivals : List Arrival := [arrival0]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLRLLStage1
