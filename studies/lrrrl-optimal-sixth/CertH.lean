import CheckH0
import CheckH4000
import CheckH8000
import CheckH12000
import CheckH16000
import CheckH20000
import CheckH24000
import CheckH28000
import CheckH32000
import CheckH36000
import CheckH40000
import CheckH44000
import CheckH48000
import CheckH52000
import CheckH56000
import CheckH60000
import CheckH64000
import CheckH68000
import CheckH72000
import CheckH76000
import CheckH80000
import CheckH84000
import CheckH88000
import CheckH92000
namespace Nine
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem checkedH : Part Role.H tabH 93107 0 93107 := (combine (combine (combine (combine chunkH0 (combine chunkH4000 chunkH8000)) (combine chunkH12000 (combine chunkH16000 chunkH20000))) (combine (combine chunkH24000 (combine chunkH28000 chunkH32000)) (combine chunkH36000 (combine chunkH40000 chunkH44000)))) (combine (combine (combine chunkH48000 (combine chunkH52000 chunkH56000)) (combine chunkH60000 (combine chunkH64000 chunkH68000))) (combine (combine chunkH72000 (combine chunkH76000 chunkH80000)) (combine chunkH84000 (combine chunkH88000 chunkH92000)))))
#print axioms checkedH
end Nine
