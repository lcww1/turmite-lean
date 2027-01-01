import CheckE0
import CheckE8192
import CheckE16384
import CheckE24576
import CheckE32768
import CheckE40960
import CheckE49152
import CheckE57344
import CheckE65536
import CheckE73728
import CheckE81920
import CheckE90112
import CheckE98304
import CheckE106496
import CheckE114688
import CheckE122880
import CheckE131072
import CheckE139264
import CheckE147456
import CheckE155648
namespace Five
set_option maxRecDepth 12000
theorem oke : Part fe tablee 160913 0 160913 := (combine (combine (combine (combine chunkE0 chunkE8192) (combine chunkE16384 (combine chunkE24576 chunkE32768))) (combine (combine chunkE40960 chunkE49152) (combine chunkE57344 (combine chunkE65536 chunkE73728)))) (combine (combine (combine chunkE81920 chunkE90112) (combine chunkE98304 (combine chunkE106496 chunkE114688))) (combine (combine chunkE122880 chunkE131072) (combine chunkE139264 (combine chunkE147456 chunkE155648)))))
theorem uppere {h} (leg : History fe fe.root h) : score fe h ≤ 1152 := by
  have u := covered oke leg 160912 (by decide) (by decide +kernel)
  have e : price (tablee 160912) = 1153 := by decide +kernel
  rw [e] at u
  omega
#print axioms uppere
end Five
