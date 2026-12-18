import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLRRRRLRLLLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLRRRRLRLLLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left],by decide⟩
def opening := prefixOf word 297

def shape : Strip :=
  ⟨[.col 5767985910033424384,.col 4612812055806738432,.col 0,.col 0,.col 0,.col 0],4615064817844117506,
   [.col 3462143450793697287,.col 4615346567883350033,.col 4615346636636389401,.col 3462143657052831769,.col 3462143657052831768,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.col 4615346636636389400,.many [4615346636636389400,4615346636636389400],.col 4615346567900135448,.col 4615346705339101211,.col 4614783549294370848,.col 2308095634013519898,.col 2306687846628511757,.col 281543763312644,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 105,
    .pass true 0 4 [5768549616219947032,5768549616219947032],
    .walk 38,
    .pass false 0 4 [4729287953990472007704,4729287953990472007704],
    .walk 34,
    .pass true 0 4 [4730441156970055565336,4730441156970055565336],
    .walk 38,
    .pass false 0 4 [9453960561344307626008,9453960561344307626008],
    .walk 30,
    .pass true 0 12 [14179786371677726801944,14179786371677726801944],
    .walk 136,
    .pass false 0 4 [14179786653221422989336,14179786653221422989336],
    .walk 52,
    .pass true 0 4 [14179786934765119176728,14179786934765119176728],
    .walk 40,
    .pass false 0 4 [14180940137744702734360,14180940137744702734360],
    .walk 216,
    .pass true 0 36 [77427940458427361725087768,77427940458427361725087768],
    .walk 296,
    .pass false 0 4 [77427941611630341308645400,77427941611630341308645400],
    .walk 76,
    .pass true 1 12 [77427943918317844171948056,77427943918317844171948056],
    .walk 118,
    .pass false 0 4 [77432667437722218424008728,77432667437722218424008728],
    .walk 53]

certify_seed "LLLLRRRRLRLLLL" 297 1 42 43 34 45 237613 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,42,43,34,237613,45,2,2,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,297,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLRRRRLRLLLL
