import CheckH0
import CheckH8192
import CheckH16384
import CheckH24576
import CheckH32768
import CheckH40960
import CheckH49152
import CheckH57344
import CheckH65536
namespace Five
set_option maxRecDepth 12000
theorem okh : Part fh tableh 65603 0 65603 := (combine (combine (combine chunkH0 chunkH8192) (combine chunkH16384 chunkH24576)) (combine (combine chunkH32768 chunkH40960) (combine chunkH49152 (combine chunkH57344 chunkH65536))))
theorem upperh {h} (leg : History fh fh.root h) : score fh h ≤ 3 := by
  have u := covered okh leg 65602 (by decide) (by decide +kernel)
  have e : price (tableh 65602) = 4 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperh
end Five
