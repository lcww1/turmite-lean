import CheckB0
import CheckB8192
import CheckB16384
import CheckB24576
import CheckB32768
import CheckB40960
import CheckB49152
import CheckB57344
import CheckB65536
import CheckB73728
import CheckB81920
import CheckB90112
import CheckB98304
import CheckB106496
import CheckB114688
import CheckB122880
import CheckB131072
import CheckB139264
import CheckB147456
import CheckB155648
import CheckB163840
import CheckB172032
import CheckB180224
import CheckB188416
import CheckB196608
import CheckB204800
import CheckB212992
import CheckB221184
import CheckB229376
import CheckB237568
import CheckB245760
namespace Five
set_option maxRecDepth 12000
theorem okb : Part fb tableb 247187 0 247187 := (combine (combine (combine (combine chunkB0 (combine chunkB8192 chunkB16384)) (combine (combine chunkB24576 chunkB32768) (combine chunkB40960 chunkB49152))) (combine (combine (combine chunkB57344 chunkB65536) (combine chunkB73728 chunkB81920)) (combine (combine chunkB90112 chunkB98304) (combine chunkB106496 chunkB114688)))) (combine (combine (combine (combine chunkB122880 chunkB131072) (combine chunkB139264 chunkB147456)) (combine (combine chunkB155648 chunkB163840) (combine chunkB172032 chunkB180224))) (combine (combine (combine chunkB188416 chunkB196608) (combine chunkB204800 chunkB212992)) (combine (combine chunkB221184 chunkB229376) (combine chunkB237568 chunkB245760)))))
theorem upperb {h} (leg : History fb fb.root h) : score fb h ≤ 1901 := by
  have u := covered okb leg 247186 (by decide) (by decide +kernel)
  have e : price (tableb 247186) = 1902 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperb
end Five
