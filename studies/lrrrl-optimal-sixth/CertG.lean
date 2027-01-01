import CheckG0
import CheckG4000
import CheckG8000
import CheckG12000
import CheckG16000
import CheckG20000
import CheckG24000
import CheckG28000
import CheckG32000
namespace Nine
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem checkedG : Part Role.G tabG 35209 0 35209 := (combine (combine (combine chunkG0 chunkG4000) (combine chunkG8000 chunkG12000)) (combine (combine chunkG16000 chunkG20000) (combine chunkG24000 (combine chunkG28000 chunkG32000))))
#print axioms checkedG
end Nine
