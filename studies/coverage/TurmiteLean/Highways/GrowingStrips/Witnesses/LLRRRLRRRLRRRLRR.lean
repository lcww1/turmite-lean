import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLRRRLRRRLRR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRRLRR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right],by decide⟩
def opening := prefixOf word 186

def shape : Strip :=
  ⟨[.col 206259130378,.col 206292684810,.col 206259122186,.col 206259122186,.col 206259122186,.col 206259122186,.col 206259122186,.col 206259122186,.col 206259122186,.many [206259122186,206259122186],.col 206259126280,.col 206259113987,.col 137472512001,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],68753051654,
   [.col 8194,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],4,.north⟩

def instructions : List Cmd :=
  [.walk 5,
    .pass false 0 4 [281749955309578,281749955309578],
    .walk 44,
    .pass true 0 20 [281750005661708,281750005661708],
    .walk 82,
    .pass false 0 4 [563293701849100,563293701849100],
    .walk 26,
    .pass true 0 4 [844837398036492,844837398036492],
    .walk 22,
    .pass false 0 4 [1154047816981594124,1154047816981594124],
    .walk 46,
    .pass true 0 4 [1154047885717848076,1154047885717848076],
    .walk 32,
    .pass false 0 4 [2307250865301405708,2307250865301405708],
    .walk 32,
    .pass true 0 4 [3460453844884963340,3460453844884963340],
    .walk 23]

certify_seed "LLRRRLRRRLRRRLRR" 186 0 69 62 72 63 631686 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,69,62,72,631686,63,2,2,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,186,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLRRRLRRRLRR
