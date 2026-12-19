import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLLRLRRLLLRLLLLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRRLLLRLLLLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩
def opening := prefixOf word 246

def shape : Strip :=
  ⟨[.col 4613938230692192265,.col 3459609076273541129,.col 33579017,.col 33579013,.col 33562624,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],3461017138435751945,
   [.col 2308377177525092362,.col 3461580088422748170,.col 3461298544743342090,.col 2308095633896034316,.col 2308377177575440397,.col 3461580088422748174,.col 3461298544743342093,.col 2308095633896034316,.col 2308377177575440397,.col 3461580088422748174,.many [3461298544743342093,2308095633896034316,2308377177575440397,3461580088422748174],.col 3461298544760123405,.col 2308095565176561676,.col 2307814158902546445,.col 2307532408980803593,.col 2306406165375889411,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],6,.north⟩

def instructions : List Cmd :=
  [.walk 19,
    .pass true 0 16 [4728133905898578960397,3461861632118935566,3461861700855185421,4728133905967315210252],
    .walk 60,
    .pass false 0 8 [9451653310272831021069,9451653310341567270924,4726981266075107246093,4726981266006370996238],
    .walk 132,
    .pass true 0 48 [23622211804939283390477,18898692682108710735886,58061506286835966352080909,58066229805958796924735500],
    .walk 148,
    .pass false 0 32 [38728142517653519835652109,58075676844767545428856844,58070953325644714856202253,38723418998530689262997518],
    .walk 244,
    .pass true 0 16 [58080401517374830528225293,79324923817337336222483271694,79324923816184133311635963917,58080400364171919680917516],
    .walk 64,
    .pass false 0 8 [79305585728895546490867474445,79305585727742343580020166668,158572429143562304971975213069,158572429144715507882822520846],
    .walk 168,
    .pass true 0 48 [974110432259604964057593459826701,974189679760208823106423226421262,396314949849216224327245021197,317067449245357175497478426636],
    .walk 132,
    .pass false 0 32 [974268927270259720400914138325005,649671164796853056394190167003148,649750412297456915443019933597709,974348174770863579449743904919566],
    .walk 241]

certify_seed "LLLRLRRLLLRLLLLL" 246 0 54 71 59 76 542600 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.north,54,71,59,542600,76,4,4,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,246,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLLRLRRLLLRLLLLL
