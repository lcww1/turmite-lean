import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 2 of LRLLLRRLLRLLLRLL. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage2
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLRRLLRLLLRLL.entry,2,[(-5,-3),(-5,-2),(-5,-1),(-5,0),(-5,1),(-5,2),(-4,-3),(-4,-2),(-4,-1),(-4,0),(-4,1),(-4,2),(-3,-3),(-3,-2),(-3,-1),(-3,0),(-3,1),(-3,2),(-2,-4),(-2,-3),(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-2,3),(-1,-4),(-1,-3),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(0,-4),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),(1,-4),(1,-3),(1,-1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)]⟩

theorem valid : basin.Valid := ⟨LRLLLRRLLRLLLRLL.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right],by decide⟩,1212⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrivals : List Arrival := [arrival0]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage2
