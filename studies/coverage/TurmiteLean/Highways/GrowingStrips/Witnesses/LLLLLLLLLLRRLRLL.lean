import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLLLLLRRLRLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLLLRRLRLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 41

def shape : Strip :=
  ⟨[.col 12685514937741623300,.col 11535690551483510799,.col 3463270038096703515,.col 3463269969360449568,.col 1156581847870857247,.col 1154892585676947485,.col 1690155949830166,.col 1408612253642773,.col 1408612253667353,.col 1127068557479961,.col 1127068557479961,.col 845524861292569,.col 845524861292569,.col 563981165105177,.col 563981165105177,.col 563981165105177,.col 563912428851225,.col 563912428851225,.col 563912428847128,.col 563912428847128,.col 563912428847128,.col 563912428847128,.col 563912428847128,.many [563912428847128,563912428847128],.col 282299828588557,.col 281543729750018,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 885,
    .pass false 0 92 [9459727420873313976344,9459727420873313976344],
    .walk 200,
    .pass true 0 4 [9460880623852897533976,9460880623852897533976],
    .walk 271]

certify_seed "LLLLLLLLLLRRLRLL" 41 0 6 27 4 23 9402 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,6,27,4,9402,23,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,41,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLLLRRLRLL
