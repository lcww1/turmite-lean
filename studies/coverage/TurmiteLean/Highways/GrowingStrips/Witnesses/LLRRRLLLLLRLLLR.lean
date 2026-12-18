import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLLLLLRLLLR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLLRLLLR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.right],by decide⟩
def opening := prefixOf word 27

def shape : Strip :=
  ⟨[.col 58047331113558163157155840,.col 38713967344938872752570368,.col 19366434171591051607805953,.col 19356987133064053058977794,.col 4726980139900305707012,.col 1154329566886543369,.col 1153766616966676492,.col 1154329566920105996,.col 1154329566886551566,.col 1154329566886543374,.col 2307532477733847052,.col 2307532477733847052,.col 1154329566886543372,.col 1154329566886543372,.col 2307532477733847052,.many [2307532477733847052,1154329566886543372,1154329566886543372,2307532477733847052],.col 2307532477733847054,.col 1154329566886543375,.col 1154329566869762058,.col 1154329498116714500,.col 1154329360610635777,.col 1154047679425155072,.col 1153203048319811584,.col 0,.col 0,.col 0,.col 0],19347536633238441047359488,
   [.col 0,.col 0,.col 0,.col 0],8,.north⟩

def instructions : List Cmd :=
  [.walk 49,
    .pass false 0 16 [1154892654278918156,1154611110582730764,2307814090166288396,2308095633862475788],
    .walk 132,
    .pass true 0 32 [4728133624423585464332,4728133624423585464332,9451653310341533712396,9451653310341533712396],
    .walk 176,
    .pass false 0 16 [9452806513321117270028,4729287108946865209356,4730440311926448766988,9453959716300700827660],
    .walk 132,
    .pass true 0 32 [19366436478841985645461516,38713970805955942502416396,38713970805955942502416396,19366436478841985645461516],
    .walk 91]

certify_seed "LLRRRLLLLLRLLLR" 27 3 20 10 8 17 2541 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.west,20,10,8,2541,17,2,2,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,27,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLLRLLLR
