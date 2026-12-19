import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 0 of LRLLLRLLRRLLRLRR. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRLLRRLLRLRRStage0
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLRLLRRLLRLRR.entry,0,[(-2,-2),(-2,-1),(-2,0),(-1,-2),(-1,-1),(-1,0),(0,-2),(0,-1),(0,0)]⟩

theorem valid : basin.Valid := ⟨LRLLLRLLRRLLRLRR.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left],by decide⟩,926⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrival1 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right],by decide⟩,894⟩
private theorem ok1 : ready basin arrival1=true := by decide +kernel

def arrivals : List Arrival := [arrival0,arrival1]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,ok1,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRLLRRLLRLRRStage0
