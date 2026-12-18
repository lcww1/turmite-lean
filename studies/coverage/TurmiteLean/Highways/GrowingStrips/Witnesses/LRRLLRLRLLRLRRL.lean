import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LRRLLRLRLLRLRRL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LRRLLRLRLLRLRRL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left],by decide⟩
def opening := prefixOf word 181

def shape : Strip :=
  ⟨[.col 9448193138177901363205,.col 9449345777932586471428,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.many [9449345777932569690116,9449345777932569690116],.col 9449345777932569690117,.col 9449345777932569694212,.col 9449345777932586467331,.col 9449345778001289162756,.col 9449346059407529623557,.col 9450498699368457064455,.col 9448192574952986140680,.col 4724673170510031384585,.col 4725825810539661520904,.col 4723519685986701291523,.col 0,.col 0,.col 0,.col 0,.col 0],4723520530892785221641,
   [.col 281681185488905,.col 4099,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.many [0]],7,.north⟩

def instructions : List Cmd :=
  [.walk 19,
    .pass false 0 4 [19356984826094869010202628,19356984826094869010202628],
    .walk 116,
    .pass true 0 4 [38704520306411805450715140,38704520306411805450715140],
    .walk 96,
    .pass false 0 4 [79286209847684583465789964292,79286209847684583465789964292],
    .walk 120,
    .pass true 0 4 [158533715175062755126129213444,158533715175062755126129213444],
    .walk 56,
    .pass false 0 4 [324756315536116053875875693740036,324756315536116053875875693740036],
    .walk 124,
    .pass true 0 4 [649354097357057044996625258266628,649354097357057044996625258266628],
    .walk 35]

certify_seed "LRRLLRLRLLRLRRL" 181 1 86 76 72 82 571063 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,86,76,72,571063,82,3,3,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,181,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LRRLLRLRLLRLRRL
