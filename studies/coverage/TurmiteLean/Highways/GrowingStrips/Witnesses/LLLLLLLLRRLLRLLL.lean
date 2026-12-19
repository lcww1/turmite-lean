import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLLLRRLLRLLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLRRLLRLLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left],by decide⟩
def opening := prefixOf word 66

def shape : Strip :=
  ⟨[.col 10379108634893250567,.col 9229002704938950672,.col 4616191405247819801,.col 4616191336511565856,.col 1156300372910919710,.col 1154048023307853852,.col 845456108240920,.col 845456108240918,.col 845387371999255,.col 845387371999255,.col 845387371995158,.col 845387371995158,.col 845387371995158,.many [845387371995158,845387371995158],.col 282231092330508,.col 281543729750018,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 525,
    .pass false 0 76 [9457420733301697634326,9457420733301697634326],
    .walk 92,
    .pass true 0 12 [14183246543635116810262,14183246543635116810262],
    .walk 195]

certify_seed "LLLLLLLLRRLLRLLL" 66 2 8 18 8 14 5580 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.south,8,18,8,5580,14,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,66,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLRRLLRLLL
