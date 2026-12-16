import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite45.Part000
import TurmiteLean.Highways.SingleRight.Finite45.Part001
import TurmiteLean.Highways.SingleRight.Finite45.Part002
import TurmiteLean.Highways.SingleRight.Finite45.Part003
import TurmiteLean.Highways.SingleRight.Finite45.Part004
import TurmiteLean.Highways.SingleRight.Finite45.Part005
import TurmiteLean.Highways.SingleRight.Finite45.Part006
import TurmiteLean.Highways.SingleRight.Finite45.Part007
import TurmiteLean.Highways.SingleRight.Finite45.Part008
import TurmiteLean.Highways.SingleRight.Finite45.Part009
import TurmiteLean.Highways.SingleRight.Finite45.Part010
import TurmiteLean.Highways.SingleRight.Finite45.Part011
import TurmiteLean.Highways.SingleRight.Finite45.Part012
import TurmiteLean.Highways.SingleRight.Finite45.Part013
import TurmiteLean.Highways.SingleRight.Finite45.Part014
import TurmiteLean.Highways.SingleRight.Finite45.Part015
import TurmiteLean.Highways.SingleRight.Finite45.Part016
import TurmiteLean.Highways.SingleRight.Finite45.Part017
import TurmiteLean.Highways.SingleRight.Finite45.Part018
import TurmiteLean.Highways.SingleRight.Finite45.Part019
import TurmiteLean.Highways.SingleRight.Finite45.Part020
import TurmiteLean.Highways.SingleRight.Finite45.Part021
import TurmiteLean.Highways.SingleRight.Finite45.Part022
import TurmiteLean.Highways.SingleRight.Finite45.Part023
import TurmiteLean.Highways.SingleRight.Finite45.Part024
import TurmiteLean.Highways.SingleRight.Finite45.Part025
import TurmiteLean.Highways.SingleRight.Finite45.Part026
import TurmiteLean.Highways.SingleRight.Finite45.Part027
import TurmiteLean.Highways.SingleRight.Finite45.Part028
import TurmiteLean.Highways.SingleRight.Finite45.Part029
import TurmiteLean.Highways.SingleRight.Finite45.Part030
import TurmiteLean.Highways.SingleRight.Finite45.Part031
import TurmiteLean.Highways.SingleRight.Finite45.Part032
import TurmiteLean.Highways.SingleRight.Finite45.Part033
import TurmiteLean.Highways.SingleRight.Finite45.Part034
import TurmiteLean.Highways.SingleRight.Finite45.Part035
import TurmiteLean.Highways.SingleRight.Finite45.Part036
import TurmiteLean.Highways.SingleRight.Finite45.Part037
import TurmiteLean.Highways.SingleRight.Finite45.Part038
import TurmiteLean.Highways.SingleRight.Finite45.Part039
import TurmiteLean.Highways.SingleRight.Finite45.Part040
import TurmiteLean.Highways.SingleRight.Finite45.Part041
import TurmiteLean.Highways.SingleRight.Finite45.Part042
import TurmiteLean.Highways.SingleRight.Finite45.Part043
import TurmiteLean.Highways.SingleRight.Finite45.Part044
import TurmiteLean.Highways.SingleRight.Finite45.Part045
import TurmiteLean.Highways.SingleRight.Finite45.Part046
import TurmiteLean.Highways.SingleRight.Finite45.Part047
import TurmiteLean.Highways.SingleRight.Finite45.Part048
import TurmiteLean.Highways.SingleRight.Finite45.Part049
import TurmiteLean.Highways.SingleRight.Finite45.Part050
import TurmiteLean.Highways.SingleRight.Finite45.Part051
import TurmiteLean.Highways.SingleRight.Finite45.Part052
import TurmiteLean.Highways.SingleRight.Finite45.Part053
import TurmiteLean.Highways.SingleRight.Finite45.Part054
import TurmiteLean.Highways.SingleRight.Finite45.Part055
import TurmiteLean.Highways.SingleRight.Finite45.Part056
import TurmiteLean.Highways.SingleRight.Finite45.Part057
import TurmiteLean.Highways.SingleRight.Finite45.Part058
import TurmiteLean.Highways.SingleRight.Finite45.Part059
import TurmiteLean.Highways.SingleRight.Finite45.Part060
import TurmiteLean.Highways.SingleRight.Finite45.Part061
import TurmiteLean.Highways.SingleRight.Finite45.Part062
import TurmiteLean.Highways.SingleRight.Finite45.Part063
import TurmiteLean.Highways.SingleRight.Finite45.Part064
import TurmiteLean.Highways.SingleRight.Finite45.Part065
import TurmiteLean.Highways.SingleRight.Finite45.Part066
import TurmiteLean.Highways.SingleRight.Finite45.Part067
import TurmiteLean.Highways.SingleRight.Finite45.Part068
import TurmiteLean.Highways.SingleRight.Finite45.Part069
import TurmiteLean.Highways.SingleRight.Finite45.Part070
import TurmiteLean.Highways.SingleRight.Finite45.Part071
import TurmiteLean.Highways.SingleRight.Finite45.Part072
import TurmiteLean.Highways.SingleRight.Finite45.Part073
import TurmiteLean.Highways.SingleRight.Finite45.Part074
import TurmiteLean.Highways.SingleRight.Finite45.Part075
import TurmiteLean.Highways.SingleRight.Finite45.Part076
import TurmiteLean.Highways.SingleRight.Finite45.Part077
import TurmiteLean.Highways.SingleRight.Finite45.Part078
import TurmiteLean.Highways.SingleRight.Finite45.Part079

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole45 srFinite45p 80 670

namespace TurmiteLean.Highways.SingleRight.Blank.Checked45

open KernelMachine

def reading : Compression.Reading :=
  ⟨45,3520820661,⟨(-69,612),.north⟩,.west,false,[43,37,38,0,2,43,40,39,1,2,0,42,42,44,1,2,0,44,41,43,1,2,0,41,41,43,43,43,0,0,42,42,0,0,0,0,0,0],41,40,1,2,1,38,2468,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole45
  exact confirm reading 670 72 77680384 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 43) (3520820661+i)) 2468 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked45
