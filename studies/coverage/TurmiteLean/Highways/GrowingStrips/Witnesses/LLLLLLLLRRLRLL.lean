import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLLLLLLRRLRLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLRRLRLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.left],by decide⟩
def opening := prefixOf word 35

def shape : Strip :=
  ⟨[.col 10379108841102000132,.col 9228721367417950221,.col 3462706813198250007,.col 3462706744461996060,.col 1156018760444911643,.col 1154329498251001881,.col 1126931051384852,.col 845387355197459,.col 845387355213845,.col 563843659026453,.col 563843659026453,.col 563843659026453,.col 563774922772501,.col 563774922772501,.col 563774922768404,.col 563774922768404,.col 563774922768404,.col 563774922768404,.col 563774922768404,.many [563774922768404,563774922768404],.col 282162356072459,.col 281543729750018,.col 0,.col 0,.col 0,.col 0],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 637,
    .pass false 0 76 [9457420451689248407572,9457420451689248407572],
    .walk 168,
    .pass true 0 4 [9458573654668831965204,9458573654668831965204],
    .walk 175]

certify_seed "LLLLLLLLRRLRLL" 35 0 6 23 4 19 5754 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,6,23,4,5754,19,2,0,2,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,35,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLLLLLLRRLRLL
