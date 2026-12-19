import TurmiteLean.Highways.AtlasSquares
import TurmiteLean.Highways.SquareCaptures.Transfer

/-! Verified arrivals at double lap 0 of LRLLLLRRRLLRLLRR. -/
namespace TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLRRRLLRLLRRStage0
open SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def basin : Basin := ⟨LRLLLLRRRLLRLLRR.entry,0,[(-2,-2),(-2,-1),(-2,0),(-2,1),(-1,-3),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(1,-3),(1,-2),(1,-1),(1,0),(1,1),(1,2),(2,-3),(2,-2),(2,-1),(2,0),(2,1),(2,2),(3,-2),(3,-1),(3,0),(3,1),(3,2)]⟩

theorem valid : basin.Valid := ⟨LRLLLLRRRLLRLLRR.verified,rfl,by decide +kernel⟩

def arrival0 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left],by decide⟩,568⟩
private theorem ok0 : ready basin arrival0=true := by decide +kernel

def arrival1 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left,.left],by decide⟩,592⟩
private theorem ok1 : ready basin arrival1=true := by decide +kernel

def arrival2 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩,396⟩
private theorem ok2 : ready basin arrival2=true := by decide +kernel

def arrival3 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right],by decide⟩,512⟩
private theorem ok3 : ready basin arrival3=true := by decide +kernel

def arrival4 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right],by decide⟩,452⟩
private theorem ok4 : ready basin arrival4=true := by decide +kernel

def arrival5 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left],by decide⟩,548⟩
private theorem ok5 : ready basin arrival5=true := by decide +kernel

def arrival6 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left],by decide⟩,428⟩
private theorem ok6 : ready basin arrival6=true := by decide +kernel

def arrival7 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,484⟩
private theorem ok7 : ready basin arrival7=true := by decide +kernel

def arrival8 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,564⟩
private theorem ok8 : ready basin arrival8=true := by decide +kernel

def arrival9 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,404⟩
private theorem ok9 : ready basin arrival9=true := by decide +kernel

def arrival10 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.left],by decide⟩,452⟩
private theorem ok10 : ready basin arrival10=true := by decide +kernel

def arrival11 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right,.right,.left],by decide⟩,520⟩
private theorem ok11 : ready basin arrival11=true := by decide +kernel

def arrival12 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left],by decide⟩,412⟩
private theorem ok12 : ready basin arrival12=true := by decide +kernel

def arrival13 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.left,.right,.right,.left],by decide⟩,424⟩
private theorem ok13 : ready basin arrival13=true := by decide +kernel

def arrival14 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,376⟩
private theorem ok14 : ready basin arrival14=true := by decide +kernel

def arrival15 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left],by decide⟩,360⟩
private theorem ok15 : ready basin arrival15=true := by decide +kernel

def arrival16 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.right,.left],by decide⟩,376⟩
private theorem ok16 : ready basin arrival16=true := by decide +kernel

def arrival17 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.right,.left,.left,.left],by decide⟩,380⟩
private theorem ok17 : ready basin arrival17=true := by decide +kernel

def arrival18 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left],by decide⟩,364⟩
private theorem ok18 : ready basin arrival18=true := by decide +kernel

def arrival19 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,356⟩
private theorem ok19 : ready basin arrival19=true := by decide +kernel

def arrival20 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.right],by decide⟩,332⟩
private theorem ok20 : ready basin arrival20=true := by decide +kernel

def arrival21 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right],by decide⟩,424⟩
private theorem ok21 : ready basin arrival21=true := by decide +kernel

def arrival22 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right,.left,.right],by decide⟩,376⟩
private theorem ok22 : ready basin arrival22=true := by decide +kernel

def arrival23 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.left],by decide⟩,368⟩
private theorem ok23 : ready basin arrival23=true := by decide +kernel

def arrival24 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,424⟩
private theorem ok24 : ready basin arrival24=true := by decide +kernel

def arrival25 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,360⟩
private theorem ok25 : ready basin arrival25=true := by decide +kernel

def arrival26 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,364⟩
private theorem ok26 : ready basin arrival26=true := by decide +kernel

def arrival27 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right,.right,.left],by decide⟩,380⟩
private theorem ok27 : ready basin arrival27=true := by decide +kernel

def arrival28 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.right,.left,.right,.left,.left],by decide⟩,380⟩
private theorem ok28 : ready basin arrival28=true := by decide +kernel

def arrival29 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left],by decide⟩,372⟩
private theorem ok29 : ready basin arrival29=true := by decide +kernel

def arrival30 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.right],by decide⟩,372⟩
private theorem ok30 : ready basin arrival30=true := by decide +kernel

def arrival31 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.right,.left,.right,.right],by decide⟩,464⟩
private theorem ok31 : ready basin arrival31=true := by decide +kernel

def arrival32 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right,.left],by decide⟩,368⟩
private theorem ok32 : ready basin arrival32=true := by decide +kernel

def arrival33 : Arrival := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.right,.right,.right],by decide⟩,444⟩
private theorem ok33 : ready basin arrival33=true := by decide +kernel

def arrivals : List Arrival := [arrival0,arrival1,arrival2,arrival3,arrival4,arrival5,arrival6,arrival7,arrival8,arrival9,arrival10,arrival11,arrival12,arrival13,arrival14,arrival15,arrival16,arrival17,arrival18,arrival19,arrival20,arrival21,arrival22,arrival23,arrival24,arrival25,arrival26,arrival27,arrival28,arrival29,arrival30,arrival31,arrival32,arrival33]

theorem checked : arrivals.all (ready basin)=true := by
  simp only [arrivals,List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,Bool.true_and]

end TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLRRRLLRLLRRStage0
