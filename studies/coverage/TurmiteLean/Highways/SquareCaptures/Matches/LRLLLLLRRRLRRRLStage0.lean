import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 0 of LRLLLLLRRRLRRRL. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage0
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLLLRRRLRRRL.entry,0,[(-3,1),(-3,2),(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),(0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-1),(2,0)]⟩

theorem valid : basin.Valid := ⟨LRLLLLLRRRLRRRL.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right],by decide⟩,302⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrival1 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left],by decide⟩,270⟩
private theorem ok1 : ready basin arrival1=true := by decide +kernel

def arrival2 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.right,.left,.left,.left],by decide⟩,270⟩
private theorem ok2 : ready basin arrival2=true := by decide +kernel

def arrival3 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left],by decide⟩,294⟩
private theorem ok3 : ready basin arrival3=true := by decide +kernel

def arrival4 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left],by decide⟩,258⟩
private theorem ok4 : ready basin arrival4=true := by decide +kernel

def arrival5 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left],by decide⟩,258⟩
private theorem ok5 : ready basin arrival5=true := by decide +kernel

def arrival6 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,258⟩
private theorem ok6 : ready basin arrival6=true := by decide +kernel

def arrival7 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.right,.right,.left],by decide⟩,258⟩
private theorem ok7 : ready basin arrival7=true := by decide +kernel

def arrival8 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left],by decide⟩,246⟩
private theorem ok8 : ready basin arrival8=true := by decide +kernel

def arrival9 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left],by decide⟩,246⟩
private theorem ok9 : ready basin arrival9=true := by decide +kernel

def arrival10 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right],by decide⟩,246⟩
private theorem ok10 : ready basin arrival10=true := by decide +kernel

def arrival11 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right],by decide⟩,278⟩
private theorem ok11 : ready basin arrival11=true := by decide +kernel

def arrival12 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left],by decide⟩,246⟩
private theorem ok12 : ready basin arrival12=true := by decide +kernel

def arrival13 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.left],by decide⟩,246⟩
private theorem ok13 : ready basin arrival13=true := by decide +kernel

def arrival14 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.right,.left],by decide⟩,250⟩
private theorem ok14 : ready basin arrival14=true := by decide +kernel

def arrival15 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left],by decide⟩,250⟩
private theorem ok15 : ready basin arrival15=true := by decide +kernel

def arrival16 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.right],by decide⟩,250⟩
private theorem ok16 : ready basin arrival16=true := by decide +kernel

def arrival17 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left],by decide⟩,258⟩
private theorem ok17 : ready basin arrival17=true := by decide +kernel

def arrival18 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left,.left],by decide⟩,266⟩
private theorem ok18 : ready basin arrival18=true := by decide +kernel

def arrivals : List Arrival := [arrival0,arrival1,arrival2,arrival3,arrival4,arrival5,arrival6,arrival7,arrival8,arrival9,arrival10,arrival11,arrival12,arrival13,arrival14,arrival15,arrival16,arrival17,arrival18]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage0
