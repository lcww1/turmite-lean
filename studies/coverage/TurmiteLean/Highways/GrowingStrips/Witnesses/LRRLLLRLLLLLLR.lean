import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LRRLLLRLLLLLLR. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LRRLLLRLLLLLLR
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩
def opening := prefixOf word 46

def shape : Strip :=
  ⟨[.col 2306406096673189890,.col 1153766135812882438,.col 1153484935764414472,.col 2306687915398299658,.col 2307250865284620300,.col 2307251002740346891,.col 2307251002773897224,.col 1154892516772839433,.col 1154892516772835338,.col 1154892516772835336,.col 1154892516772835336,.col 1154892516789616649,.col 1154892516789616649,.col 1154892516789616649,.many [1154892516789616649,1154892516789616649],.col 1154892516756062219,.col 1153484935764414475,.col 206343024649,.col 68853743623,.col 68803387395,.col 68736253952,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.many [0,0]],1153203048303034368,
   [.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 23,
    .pass false 0 4 [4724674296891041677321,4724674296891041677321],
    .walk 36,
    .pass true 0 4 [4725827499870625234953,4725827499870625234953],
    .walk 100,
    .pass false 0 4 [19352261307816807065747465,19352261307816807065747465],
    .walk 42,
    .pass true 0 4 [19356984827221181317808137,19356984827221181317808137],
    .walk 82,
    .pass false 0 4 [79266862312205392841657057289,79266862312205392841657057289],
    .walk 6,
    .pass true 0 4 [79286209847685709778097569801,79286209847685709778097569801],
    .walk 146,
    .pass false 0 4 [324677068030788676830527662096393,324677068030788676830527662096393],
    .walk 6,
    .pass true 0 4 [324756315536116055002188001345545,324756315536116055002188001345545],
    .walk 146,
    .pass false 0 20 [324994096747169150151041900118025,324994096747169150151041900118025],
    .walk 44,
    .pass true 0 4 [324994096751892669555416152178697,324994096751892669555416152178697],
    .walk 48,
    .pass false 0 12 [324994096761340861567144239857673,324994096761340861567144239857673],
    .walk 12,
    .pass true 0 4 [325073344266668239738804579106825,325073344266668239738804579106825],
    .walk 117]

certify_seed "LRRLLLRLLLLLLR" 46 2 11 29 9 15 3622 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.south,11,29,9,3622,15,4,0,4,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,46,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LRRLLLRLLLLLLR
