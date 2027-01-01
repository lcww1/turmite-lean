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
import CheckD114688
import CheckD122880
import CheckD131072
import CheckD139264
namespace Seven
set_option maxRecDepth 12000
theorem okd : Part fd tabled 140770 0 140770 := (combine (combine (combine (combine chunkD0 chunkD8192) (combine chunkD16384 chunkD24576)) (combine (combine chunkD32768 chunkD40960) (combine chunkD49152 (combine chunkD57344 chunkD65536)))) (combine (combine (combine chunkD73728 chunkD81920) (combine chunkD90112 chunkD98304)) (combine (combine chunkD106496 chunkD114688) (combine chunkD122880 (combine chunkD131072 chunkD139264)))))
def bitsd : Nat := 0xf
theorem attaind {h} (leg : History fd fd.root h) : bitsd.testBit (score fd h) = true := by
  have u := covered okd leg 140769 (by decide) (by decide +kernel)
  have e : mask (tabled 140769) = bitsd := by decide +kernel
  rw [e] at u
  exact u
#print axioms attaind
end Seven
