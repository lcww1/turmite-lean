import TurmiteLean.Highways.GrowingStrips.Seed
import TurmiteLean.Highways.GrowingStrips.Family

/-! Blank-start strip witness for the literal word LLRRRLLLLLRLLLL. -/
namespace TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLLRLLLL
open SweepTape
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false

def word : Word := ⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩
def opening := prefixOf word 251

def shape : Strip :=
  ⟨[.col 206309470221,.col 206292684807,.col 206259113987,.col 137472512001,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],137556443150,
   [.col 68820185100,.col 137556439052,.col 137573220364,.col 137573220364,.col 137556439052,.col 137556439052,.col 137573220364,.many [137573220364,137556439052,137556439052,137573220364],.col 137539670029,.col 137522888719,.col 137522892816,.col 137522892816,.col 137522888719,.col 137522888719,.col 68820185102,.col 68820185100,.col 68820185100,.col 68853739534,.col 68853747728,.col 68769845258,.col 16781314,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0,.col 0],4,.north⟩

def instructions : List Cmd :=
  [.walk 33,
    .pass true 0 8 [206309474316,206309474316,206292693004,206292693004],
    .walk 40,
    .pass false 0 8 [281750005661708,281749988880396,281749988880396,281750005661708],
    .walk 16,
    .pass true 0 8 [281818741915660,281818741915660,281818725134348,281818725134348],
    .walk 184,
    .pass false 0 16 [281887478169612,281887478169612,281956214423564,281956214423564],
    .walk 128,
    .pass true 0 40 [2307532477733847052,2307532546470101004,2307532546470101004,2307532477733847052],
    .walk 88,
    .pass false 0 16 [2307814090166288396,2308095633862475788,2308095633862475788,2307814090166288396],
    .walk 108,
    .pass true 0 8 [3461017069749846028,3461017069749846028,3461298613446033420,3461298613446033420],
    .walk 80,
    .pass false 0 8 [4726980421444001906700,4726980702987698094092,4726980702987698094092,4726980421444001906700],
    .walk 24,
    .pass true 0 8 [4728133624423585464332,4728133624423585464332,4728133905967281651724,4728133905967281651724],
    .walk 276,
    .pass false 0 16 [4730440311926448766988,4730440311926448766988,4729287108946865209356,4729287108946865209356],
    .walk 152,
    .pass true 0 40 [38713971959158922085974028,38713970805955942502416396,38713970805955942502416396,38713971959158922085974028],
    .walk 200,
    .pass false 0 16 [38723418997967670590095372,38718695478563296338034700,38718695478563296338034700,38723418997967670590095372],
    .walk 79]

certify_seed "LLRRRLLLLLRLLLL" 251 3 67 61 43 71 607437 using opening as entryTape entry

def specimen : Case :=
  ⟨opening,.west,67,61,43,607437,71,4,4,0,shape,instructions⟩

private theorem valid : Verified specimen := by
  refine ⟨⟨entryTape,entry,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def family : Family := ⟨word,251,specimen,rfl,valid⟩

end TurmiteLean.Highways.GrowingStrips.Witness.LLRRRLLLLLRLLLL
