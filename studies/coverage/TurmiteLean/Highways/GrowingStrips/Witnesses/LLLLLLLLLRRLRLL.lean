import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLLLLRRLRLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLLRRLRLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 38

def shape : Strip :=
  ⟨[.col 11532311889421811716,.col 10382205959450730510,.col 3462988425647476761,.col 3462988356911222814,.col 1156300304157884445,.col 1154611041963974683,.col 1408543500607509,.col 1126999804420116,.col 1126999804440599,.col 845456108253207,.col 845456108253207,.col 563912412065815,.col 563912412065815,.col 563912412065815,.col 563843675811863,.col 563843675811863,.col 563843675807766,.col 563843675807766,.col 563843675807766,.col 563843675807766,.col 563843675807766,.many [563843675807766,563843675807766],.col 282231092330508,.col 281543729750018,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 757,
    .pass false 0 84 [9458573936281281191958,9458573936281281191958],
    .walk 184,
    .pass true 0 4 [9459727139260864749590,9459727139260864749590],
    .walk 219]

certify_seed "LLLLLLLLLRRLRLL" 38 0 6 25 4 21 7430 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,6,25,4,7430,21,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,38,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLLRRLRLL
