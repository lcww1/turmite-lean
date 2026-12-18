import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LRRLLRLRLLRRRLLR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LRRLLRLRLLRRRLLR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.right],by decide⟩
def opening := prefixOf word 166

def shape : Strip :=
  ⟨[.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.col 9449345777932569690116,.many [9449345777932569690116,9449345777932569690116],.col 9449345777932569690117,.col 9449345777932569694212,.col 9449345777932586467331,.col 9449345778001289162756,.col 9449346059407529623557,.col 9450498699368457064455,.col 9448192574952986140680,.col 4724673170510031384585,.col 4725825810539661520904,.col 4723519685986701291523,.col 0,.col 0,.col 0,.col 0,.col 0],14171712542345911091204,
   [.col 18898691837340065746949,.col 14177478275975094505480,.col 4725826092083424825352,.col 68769820676,.col 1,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.many [0]],7,.north⟩

def instructions : List Cmd :=
  [.walk 19,
    .pass false 0 4 [19356984826094869010202628,19356984826094869010202628],
    .walk 116,
    .pass true 0 4 [38704520306411805450715140,38704520306411805450715140],
    .walk 68,
    .pass false 0 4 [79286209847684583465789964292,79286209847684583465789964292],
    .walk 120,
    .pass true 0 4 [158533715175062755126129213444,158533715175062755126129213444],
    .walk 76,
    .pass false 0 4 [324756315536116053875875693740036,324756315536116053875875693740036],
    .walk 124,
    .pass true 0 4 [649354097357057044996625258266628,649354097357057044996625258266628],
    .walk 75]

certify_seed "LRRLLRLRLLRRRLLR" 166 1 111 78 71 69 658041 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.east,111,78,71,658041,69,3,3,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,166,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LRRLLRLRLLRRRLLR
