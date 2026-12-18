import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLRRRLRRLRL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRLRL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left],by decide⟩
def opening := prefixOf word 191

def shape : Strip :=
  ⟨[.col 206259130378,.col 206259130378,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.many [206259130380,206259130380],.col 206259126280,.col 206259113987,.col 137472512001,.col 0,.col 0,.col 0,.col 0],137539653642,
   [.col 68769828870,.col 16781314,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],4,.north⟩

def instructions : List Cmd :=
  [.walk 5,
    .pass false 0 4 [281749955317772,281749955317772],
    .walk 68,
    .pass true 0 4 [281749972099084,281749972099084],
    .walk 68,
    .pass false 0 4 [563293668286476,563293668286476],
    .walk 60,
    .pass true 0 4 [844837364473868,844837364473868],
    .walk 72,
    .pass false 0 4 [1154047816948031500,1154047816948031500],
    .walk 120,
    .pass true 1 20 [1154048023190355980,1154048023190355980],
    .walk 250,
    .pass false 0 4 [2307251002773913612,2307251002773913612],
    .walk 44,
    .pass true 0 4 [3460453982357471244,3460453982357471244],
    .walk 41]

certify_seed "LLRRRLRRRLRRLRL" 191 1 71 61 66 62 515171 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,71,61,66,515171,62,2,2,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,191,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRLRL
