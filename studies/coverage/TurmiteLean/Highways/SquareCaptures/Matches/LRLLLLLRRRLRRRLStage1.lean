import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 1 of LRLLLLLRRRLRRRL. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage1
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLLLRRRLRRRL.entry,1,[(-4,-3),(-4,-2),(-4,-1),(-4,0),(-4,1),(-3,-3),(-3,-2),(-3,-1),(-3,0),(-3,1),(-3,2),(-3,3),(-3,4),(-2,-4),(-2,-3),(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-2,3),(-2,4),(-1,-4),(-1,-3),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(-1,3),(-1,4),(0,-4),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),(0,4),(1,-4),(1,-3),(1,-2),(1,-1),(1,0),(1,1),(1,2),(1,3),(2,-4),(2,-3),(2,-2),(2,-1),(2,0),(2,1),(2,2),(2,3),(3,-4),(3,-3),(3,-2),(3,-1),(3,0),(3,1),(3,2),(3,3),(4,-4),(4,-3),(4,-2),(4,-1),(4,0),(4,1),(4,2),(4,3)]⟩

theorem valid : basin.Valid := ⟨LRLLLLLRRRLRRRL.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right],by decide⟩,714⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrival1 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.left,.left,.right,.right,.left,.right],by decide⟩,754⟩
private theorem ok1 : ready basin arrival1=true := by decide +kernel

def arrival2 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,758⟩
private theorem ok2 : ready basin arrival2=true := by decide +kernel

def arrivals : List Arrival := [arrival0,arrival1,arrival2]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,ok1,ok2,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage1
