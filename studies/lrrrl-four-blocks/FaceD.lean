import CheckD0
import CheckD8192
import CheckD16384
import CheckD24576
import CheckD32768
import CheckD40960
import CheckD49152
import CheckD57344
import CheckD65536
import CheckD73728
import CheckD81920
import CheckD90112
import CheckD98304
import CheckD106496
namespace Four
set_option maxRecDepth 12000
theorem okd : Part fd tabled 106751 0 106751 := (combine (combine (combine chunkD0 (combine chunkD8192 chunkD16384)) (combine (combine chunkD24576 chunkD32768) (combine chunkD40960 chunkD49152))) (combine (combine chunkD57344 (combine chunkD65536 chunkD73728)) (combine (combine chunkD81920 chunkD90112) (combine chunkD98304 chunkD106496))))
theorem upperd {h} (leg : History fd fd.root h) : score fd h ≤ (187 : Int) := by
  have u := covered okd leg 106750 (by decide) (by decide +kernel)
  have e : price (tabled 106750) = 4283 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperd
end Four
