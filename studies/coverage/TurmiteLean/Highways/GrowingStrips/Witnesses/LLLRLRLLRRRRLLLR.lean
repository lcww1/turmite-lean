import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLRLRLLRRRRLLLR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRLLRRRRLLLR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right],by decide⟩
def opening := prefixOf word 206

def shape : Strip :=
  ⟨[.col 67141645,.col 50376722,.col 50380814,.col 50360327,.col 8194,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],50356232,
   [.col 33579016,.col 33579016,.col 33579016,.col 33579016,.many [33579016,33579016],.col 33579018,.col 33579016,.col 33562626,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],3,.north⟩

def instructions : List Cmd :=
  [.walk 3,
    .pass true 0 12 [68803395592,68803395592],
    .walk 76,
    .pass false 0 4 [137539649544,137539649544],
    .walk 79]

certify_seed "LLLRLRLLRRRRLLLR" 206 3 50 57 54 60 372835 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.west,50,57,54,372835,60,1,1,1,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,206,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRLLRRRRLLLR
