import CheckW0
import CheckW4000
import CheckW8000
import CheckW12000
import CheckW16000
import CheckW20000
import CheckW24000
import CheckW28000
import CheckW32000
namespace Nine
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem checkedW : Part Role.W tabW 35209 0 35209 := (combine (combine (combine chunkW0 chunkW4000) (combine chunkW8000 chunkW12000)) (combine (combine chunkW16000 chunkW20000) (combine chunkW24000 (combine chunkW28000 chunkW32000))))
#print axioms checkedW
end Nine
