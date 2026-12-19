import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLRRRLRRRRRL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRRRRL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.right,.right,.right,.left],by decide⟩
def opening := prefixOf word 143

def shape : Strip :=
  ⟨[.col 206259130378,.col 206259130378,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.col 206259130380,.many [206259130380,206259130380],.col 206259122186,.col 206259122186,.col 206259126280,.col 206259113987,.col 137472512001,.col 0,.col 0,.col 0,.col 0],137539653642,
   [.col 68769828870,.col 16781314,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],4,.north⟩

def instructions : List Cmd :=
  [.walk 5,
    .pass false 0 4 [281749955317772,281749955317772],
    .walk 78,
    .pass true 0 4 [281749972099084,281749972099084],
    .walk 54,
    .pass false 0 4 [563293668286476,563293668286476],
    .walk 54,
    .pass true 0 4 [844837364473868,844837364473868],
    .walk 60,
    .pass false 0 4 [1154047816948031500,1154047816948031500],
    .walk 92,
    .pass true 1 20 [1154048023190355980,1154048023190355980],
    .walk 214,
    .pass false 0 4 [2307251002773913612,2307251002773913612],
    .walk 40,
    .pass true 0 4 [3460453982357471244,3460453982357471244],
    .walk 35]

certify_seed "LLRRRLRRRLRRRRRL" 143 2 66 56 48 62 278092 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.south,66,56,48,278092,62,2,2,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,143,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRRRRL
