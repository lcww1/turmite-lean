import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLLLLRRRLLLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLRRRLLLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩
def opening := prefixOf word 25

def shape : Strip :=
  ⟨[.col 58047331113558231893409792,.col 38713967345502097634234368,.col 19366434172154276523032577,.col 19356987133064121812025350,.col 4726980139831552679946,.col 1154329498133504010,.col 1153766410757910538,.col 1154329360677781515,.col 1154329498116726796,.col 1154329498150281226,.col 2307532477717065738,.col 2307532477717061643,.col 1154329498133504010,.col 1154329498133504010,.col 2307532477717061642,.col 2307532477717061642,.many [1154329498133504010,1154329498133504010,2307532477717061642,2307532477717061642],.col 2307532477717061642,.col 2307532477717061642,.col 2307532477717061643,.col 2307532477717061641,.col 1154329498116714500,.col 1154329360610635777,.col 1154047679425155072,.col 1153203048319811584,.col 0,.col 0,.col 0,.col 0],19347536633238441047359488,
   [.col 0,.col 0,.col 0,.col 0],8,.north⟩

def instructions : List Cmd :=
  [.walk 73,
    .pass false 0 8 [2307814021413249034,2307814021413249034,1154611041829691402,1154611041829691402],
    .walk 104,
    .pass true 0 32 [9451653028729084485642,9451653028729084485642,4728133624354832424970,4728133624354832424970],
    .walk 160,
    .pass false 0 8 [4729286827334415982602,9452806231708668043274,9452806231708668043274,4729286827334415982602],
    .walk 106,
    .pass true 0 32 [19366435325357393612677130,19366435325357393612677130,38713970805674330053189642,38713970805674330053189642],
    .walk 121]

certify_seed "LLRRRLLLLRRRLLLL" 25 0 14 18 7 14 2028 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,14,18,7,2028,14,2,2,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,25,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLRRRLLLL
