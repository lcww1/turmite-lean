import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLLLLRLLRLLR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLRLLRLLR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left,.right],by decide⟩
def opening := prefixOf word 170

def shape : Strip :=
  ⟨[.col 58047331113558300629663744,.col 38713967345502166353707008,.col 19366434172154276506255362,.col 19356987133064121812029447,.col 4726980139831552679946,.col 1154329498133504010,.col 1153766548213637130,.col 1154329498167066634,.col 1154329498133512204,.col 1154329498133504012,.col 2307532477717061642,.col 2307532477717061642,.col 1154329498133504010,.col 1154329498133504010,.col 2307532477717061642,.many [2307532477717061642,1154329498133504010,1154329498133504010,2307532477717061642],.col 2307532477717061644,.col 1154329498133504013,.col 1154329498133504009,.col 2307532477700272132,.col 2307532340194193409,.col 1154047679425155072,.col 1153203048319811584,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],19347536633238441047359488,
   [.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],8,.north⟩

def instructions : List Cmd :=
  [.walk 49,
    .pass false 0 8 [1154611041829691402,1154611041829691402,2307814021413249034,2307814021413249034],
    .walk 100,
    .pass true 0 32 [4728133624354832424970,4728133624354832424970,9451653028729084485642,9451653028729084485642],
    .walk 172,
    .pass false 0 8 [9452806231708668043274,4729286827334415982602,4729286827334415982602,9452806231708668043274],
    .walk 120,
    .pass true 0 32 [19366435325357393612677130,38713970805674330053189642,38713970805674330053189642,19366435325357393612677130],
    .walk 91]

certify_seed "LLRRRLLLLRLLRLLR" 170 1 35 47 51 50 198319 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,35,47,51,198319,50,2,2,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,170,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLRLLRLLR
