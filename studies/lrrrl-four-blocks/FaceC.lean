import CheckC0
import CheckC8192
import CheckC16384
import CheckC24576
import CheckC32768
import CheckC40960
import CheckC49152
import CheckC57344
import CheckC65536
import CheckC73728
import CheckC81920
import CheckC90112
import CheckC98304
namespace Four
set_option maxRecDepth 12000
theorem okc : Part fc tablec 103541 0 103541 := (combine (combine (combine chunkC0 (combine chunkC8192 chunkC16384)) (combine chunkC24576 (combine chunkC32768 chunkC40960))) (combine (combine chunkC49152 (combine chunkC57344 chunkC65536)) (combine (combine chunkC73728 chunkC81920) (combine chunkC90112 chunkC98304))))
theorem upperc {h} (leg : History fc fc.root h) : score fc h ≤ (145 : Int) := by
  have u := covered okc leg 103540 (by decide) (by decide +kernel)
  have e : price (tablec 103540) = 4241 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperc
end Four
