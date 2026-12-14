import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite12.Part000
import TurmiteLean.Highways.SingleRight.Finite12.Part001
import TurmiteLean.Highways.SingleRight.Finite12.Part002
import TurmiteLean.Highways.SingleRight.Finite12.Part003
import TurmiteLean.Highways.SingleRight.Finite12.Part004
import TurmiteLean.Highways.SingleRight.Finite12.Part005
import TurmiteLean.Highways.SingleRight.Finite12.Part006
import TurmiteLean.Highways.SingleRight.Finite12.Part007
import TurmiteLean.Highways.SingleRight.Finite12.Part008
import TurmiteLean.Highways.SingleRight.Finite12.Part009
import TurmiteLean.Highways.SingleRight.Finite12.Part010
import TurmiteLean.Highways.SingleRight.Finite12.Part011
import TurmiteLean.Highways.SingleRight.Finite12.Part012
import TurmiteLean.Highways.SingleRight.Finite12.Part013
import TurmiteLean.Highways.SingleRight.Finite12.Part014
import TurmiteLean.Highways.SingleRight.Finite12.Part015
import TurmiteLean.Highways.SingleRight.Finite12.Part016
import TurmiteLean.Highways.SingleRight.Finite12.Part017
import TurmiteLean.Highways.SingleRight.Finite12.Part018
import TurmiteLean.Highways.SingleRight.Finite12.Part019
import TurmiteLean.Highways.SingleRight.Finite12.Part020
import TurmiteLean.Highways.SingleRight.Finite12.Part021
import TurmiteLean.Highways.SingleRight.Finite12.Part022
import TurmiteLean.Highways.SingleRight.Finite12.Part023
import TurmiteLean.Highways.SingleRight.Finite12.Part024
import TurmiteLean.Highways.SingleRight.Finite12.Part025
import TurmiteLean.Highways.SingleRight.Finite12.Part026
import TurmiteLean.Highways.SingleRight.Finite12.Part027
import TurmiteLean.Highways.SingleRight.Finite12.Part028
import TurmiteLean.Highways.SingleRight.Finite12.Part029
import TurmiteLean.Highways.SingleRight.Finite12.Part030
import TurmiteLean.Highways.SingleRight.Finite12.Part031
import TurmiteLean.Highways.SingleRight.Finite12.Part032
import TurmiteLean.Highways.SingleRight.Finite12.Part033
import TurmiteLean.Highways.SingleRight.Finite12.Part034
import TurmiteLean.Highways.SingleRight.Finite12.Part035
import TurmiteLean.Highways.SingleRight.Finite12.Part036
import TurmiteLean.Highways.SingleRight.Finite12.Part037
import TurmiteLean.Highways.SingleRight.Finite12.Part038
import TurmiteLean.Highways.SingleRight.Finite12.Part039
import TurmiteLean.Highways.SingleRight.Finite12.Part040
import TurmiteLean.Highways.SingleRight.Finite12.Part041
import TurmiteLean.Highways.SingleRight.Finite12.Part042
import TurmiteLean.Highways.SingleRight.Finite12.Part043
import TurmiteLean.Highways.SingleRight.Finite12.Part044
import TurmiteLean.Highways.SingleRight.Finite12.Part045
import TurmiteLean.Highways.SingleRight.Finite12.Part046
import TurmiteLean.Highways.SingleRight.Finite12.Part047
import TurmiteLean.Highways.SingleRight.Finite12.Part048
import TurmiteLean.Highways.SingleRight.Finite12.Part049
import TurmiteLean.Highways.SingleRight.Finite12.Part050
import TurmiteLean.Highways.SingleRight.Finite12.Part051
import TurmiteLean.Highways.SingleRight.Finite12.Part052
import TurmiteLean.Highways.SingleRight.Finite12.Part053
import TurmiteLean.Highways.SingleRight.Finite12.Part054
import TurmiteLean.Highways.SingleRight.Finite12.Part055
import TurmiteLean.Highways.SingleRight.Finite12.Part056
import TurmiteLean.Highways.SingleRight.Finite12.Part057
import TurmiteLean.Highways.SingleRight.Finite12.Part058
import TurmiteLean.Highways.SingleRight.Finite12.Part059
import TurmiteLean.Highways.SingleRight.Finite12.Part060
import TurmiteLean.Highways.SingleRight.Finite12.Part061
import TurmiteLean.Highways.SingleRight.Finite12.Part062
import TurmiteLean.Highways.SingleRight.Finite12.Part063
import TurmiteLean.Highways.SingleRight.Finite12.Part064
import TurmiteLean.Highways.SingleRight.Finite12.Part065
import TurmiteLean.Highways.SingleRight.Finite12.Part066
import TurmiteLean.Highways.SingleRight.Finite12.Part067
import TurmiteLean.Highways.SingleRight.Finite12.Part068
import TurmiteLean.Highways.SingleRight.Finite12.Part069

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole12 srFinite12p 70 546

namespace TurmiteLean.Highways.SingleRight.Blank.Checked12

open KernelMachine

def reading : Compression.Reading :=
  ⟨12,820665929,⟨(183,724),.north⟩,.west,false,[10,4,5,6,8,10,7,6,7,8,0,9,9,11,11,0,0,11,8,10,11,0,0,8,8,10,10,10,0,0,9,9,0,0,0,0,0,0],10,1,1,0,7,5,620,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole12
  exact confirm reading 546 23 67960064 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 10) (820665929+i)) 620 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked12
