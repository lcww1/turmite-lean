import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLRLRLLRRRRLLRL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRLLRRRRLLRL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.right,.left,.left,.right,.left],by decide⟩
def opening := prefixOf word 225

def shape : Strip :=
  ⟨[.col 1126449796907020,.col 844768611446801,.col 68820197390,.col 137556434952,.col 137472520195,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],844837381242888,
   [.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.col 563362404532232,.many [563362404532232,563362404532232],.col 563362370969608,.col 563087425953802,.col 33579016,.col 33562626,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],5,.north⟩

def instructions : List Cmd :=
  [.walk 89,
    .pass true 1 12 [1154329429380464648,1154329429380464648],
    .walk 138,
    .pass false 0 4 [2307532408964022280,2307532408964022280],
    .walk 119]

certify_seed "LLLRLRLLRRRRLLRL" 225 1 59 76 69 73 739037 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,59,76,69,739037,73,1,1,1,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,225,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRLLRRRRLLRL
