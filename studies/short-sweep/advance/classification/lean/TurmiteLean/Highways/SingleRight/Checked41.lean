import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite41.Part000
import TurmiteLean.Highways.SingleRight.Finite41.Part001
import TurmiteLean.Highways.SingleRight.Finite41.Part002
import TurmiteLean.Highways.SingleRight.Finite41.Part003
import TurmiteLean.Highways.SingleRight.Finite41.Part004
import TurmiteLean.Highways.SingleRight.Finite41.Part005
import TurmiteLean.Highways.SingleRight.Finite41.Part006
import TurmiteLean.Highways.SingleRight.Finite41.Part007
import TurmiteLean.Highways.SingleRight.Finite41.Part008
import TurmiteLean.Highways.SingleRight.Finite41.Part009
import TurmiteLean.Highways.SingleRight.Finite41.Part010
import TurmiteLean.Highways.SingleRight.Finite41.Part011
import TurmiteLean.Highways.SingleRight.Finite41.Part012
import TurmiteLean.Highways.SingleRight.Finite41.Part013
import TurmiteLean.Highways.SingleRight.Finite41.Part014
import TurmiteLean.Highways.SingleRight.Finite41.Part015
import TurmiteLean.Highways.SingleRight.Finite41.Part016
import TurmiteLean.Highways.SingleRight.Finite41.Part017
import TurmiteLean.Highways.SingleRight.Finite41.Part018
import TurmiteLean.Highways.SingleRight.Finite41.Part019
import TurmiteLean.Highways.SingleRight.Finite41.Part020
import TurmiteLean.Highways.SingleRight.Finite41.Part021
import TurmiteLean.Highways.SingleRight.Finite41.Part022
import TurmiteLean.Highways.SingleRight.Finite41.Part023
import TurmiteLean.Highways.SingleRight.Finite41.Part024
import TurmiteLean.Highways.SingleRight.Finite41.Part025
import TurmiteLean.Highways.SingleRight.Finite41.Part026
import TurmiteLean.Highways.SingleRight.Finite41.Part027
import TurmiteLean.Highways.SingleRight.Finite41.Part028
import TurmiteLean.Highways.SingleRight.Finite41.Part029
import TurmiteLean.Highways.SingleRight.Finite41.Part030
import TurmiteLean.Highways.SingleRight.Finite41.Part031
import TurmiteLean.Highways.SingleRight.Finite41.Part032
import TurmiteLean.Highways.SingleRight.Finite41.Part033
import TurmiteLean.Highways.SingleRight.Finite41.Part034
import TurmiteLean.Highways.SingleRight.Finite41.Part035
import TurmiteLean.Highways.SingleRight.Finite41.Part036
import TurmiteLean.Highways.SingleRight.Finite41.Part037
import TurmiteLean.Highways.SingleRight.Finite41.Part038
import TurmiteLean.Highways.SingleRight.Finite41.Part039
import TurmiteLean.Highways.SingleRight.Finite41.Part040
import TurmiteLean.Highways.SingleRight.Finite41.Part041
import TurmiteLean.Highways.SingleRight.Finite41.Part042
import TurmiteLean.Highways.SingleRight.Finite41.Part043
import TurmiteLean.Highways.SingleRight.Finite41.Part044
import TurmiteLean.Highways.SingleRight.Finite41.Part045
import TurmiteLean.Highways.SingleRight.Finite41.Part046
import TurmiteLean.Highways.SingleRight.Finite41.Part047
import TurmiteLean.Highways.SingleRight.Finite41.Part048
import TurmiteLean.Highways.SingleRight.Finite41.Part049
import TurmiteLean.Highways.SingleRight.Finite41.Part050
import TurmiteLean.Highways.SingleRight.Finite41.Part051
import TurmiteLean.Highways.SingleRight.Finite41.Part052
import TurmiteLean.Highways.SingleRight.Finite41.Part053
import TurmiteLean.Highways.SingleRight.Finite41.Part054
import TurmiteLean.Highways.SingleRight.Finite41.Part055
import TurmiteLean.Highways.SingleRight.Finite41.Part056
import TurmiteLean.Highways.SingleRight.Finite41.Part057
import TurmiteLean.Highways.SingleRight.Finite41.Part058
import TurmiteLean.Highways.SingleRight.Finite41.Part059
import TurmiteLean.Highways.SingleRight.Finite41.Part060
import TurmiteLean.Highways.SingleRight.Finite41.Part061
import TurmiteLean.Highways.SingleRight.Finite41.Part062
import TurmiteLean.Highways.SingleRight.Finite41.Part063
import TurmiteLean.Highways.SingleRight.Finite41.Part064
import TurmiteLean.Highways.SingleRight.Finite41.Part065
import TurmiteLean.Highways.SingleRight.Finite41.Part066
import TurmiteLean.Highways.SingleRight.Finite41.Part067
import TurmiteLean.Highways.SingleRight.Finite41.Part068
import TurmiteLean.Highways.SingleRight.Finite41.Part069
import TurmiteLean.Highways.SingleRight.Finite41.Part070
import TurmiteLean.Highways.SingleRight.Finite41.Part071
import TurmiteLean.Highways.SingleRight.Finite41.Part072
import TurmiteLean.Highways.SingleRight.Finite41.Part073

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole41 srFinite41p 74 624

namespace TurmiteLean.Highways.SingleRight.Blank.Checked41

open KernelMachine

def reading : Compression.Reading :=
  ⟨41,2982322468,⟨(658,-436),.east⟩,.north,false,[39,0,1,36,38,39,3,2,37,38,0,38,38,40,40,0,0,40,37,39,40,0,0,37,37,39,39,39,0,0,38,38,0,0,0,0,0,0],39,0,34,0,37,1,2244,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole41
  exact Horizontal.confirm reading 624 36 72204928 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 39) (2982322468+i)) 2244 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked41
