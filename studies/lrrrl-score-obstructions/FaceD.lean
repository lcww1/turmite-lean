import CheckD0
import CheckD8192
import CheckD16384
import CheckD24576
import CheckD32768
import CheckD40960
import CheckD49152
namespace Five
set_option maxRecDepth 12000
theorem okd : Part fd tabled 49548 0 49548 := (combine (combine chunkD0 (combine chunkD8192 chunkD16384)) (combine (combine chunkD24576 chunkD32768) (combine chunkD40960 chunkD49152)))
theorem upperd {h} (leg : History fd fd.root h) : score fd h ≤ 928 := by
  have u := covered okd leg 49547 (by decide) (by decide +kernel)
  have e : price (tabled 49547) = 929 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperd
end Five
