import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLLRRLRLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLRRLRLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 32

def shape : Strip :=
  ⟨[.col 9225905792782188548,.col 8075236775385169932,.col 3462425200749023253,.col 3462425132012769306,.col 1155737216731938841,.col 1154047954538029079,.col 845318602162195,.col 563774905974802,.col 563774905987091,.col 563774905987091,.col 563706169733139,.col 563706169733139,.col 563706169729042,.col 563706169729042,.col 563706169729042,.col 563706169729042,.col 563706169729042,.many [563706169729042,563706169729042],.col 282093619814410,.col 281543729750018,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 525,
    .pass false 0 68 [9456266967097215623186,9456266967097215623186],
    .walk 152,
    .pass true 0 4 [9457420170076799180818,9457420170076799180818],
    .walk 139]

certify_seed "LLLLLLLRRLRLL" 32 0 6 21 4 17 4350 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,6,21,4,4350,17,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,32,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLRRLRLL
