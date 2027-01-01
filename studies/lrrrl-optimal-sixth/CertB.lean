import CheckB0
import CheckB4000
import CheckB8000
import CheckB12000
import CheckB16000
import CheckB20000
import CheckB24000
import CheckB28000
import CheckB32000
namespace Nine
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem checkedB : Extra.Part Role.G tabB 35209 0 35209 := (Extra.combine (Extra.combine (Extra.combine chunkB0 chunkB4000) (Extra.combine chunkB8000 chunkB12000)) (Extra.combine (Extra.combine chunkB16000 chunkB20000) (Extra.combine chunkB24000 (Extra.combine chunkB28000 chunkB32000))))
#print axioms checkedB
end Nine
