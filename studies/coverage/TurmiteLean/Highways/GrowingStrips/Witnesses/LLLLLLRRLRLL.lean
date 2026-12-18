import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLRRLRLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLRRLRLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 29

def shape : Strip :=
  ⟨[.col 8072702744462376964,.col 6921752183352389643,.col 3462143588299796499,.col 3462143519563542552,.col 1155455673018966039,.col 1153766410825056277,.col 563706152939538,.col 563706152939537,.col 563637416693777,.col 563637416693777,.col 563637416689680,.col 563637416689680,.col 563637416689680,.col 563637416689680,.col 563637416689680,.many [563637416689680,563637416689680],.col 282024883556361,.col 281543729750018,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 413,
    .pass false 0 60 [9455113482505182838800,9455113482505182838800],
    .walk 136,
    .pass true 0 4 [9456266685484766396432,9456266685484766396432],
    .walk 119]

certify_seed "LLLLLLRRLRLL" 29 0 6 19 4 15 3194 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,6,19,4,3194,15,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,29,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLRRLRLL
