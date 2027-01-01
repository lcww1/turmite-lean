import CheckC0
import CheckC8192
import CheckC16384
import CheckC24576
import CheckC32768
import CheckC40960
import CheckC49152
import CheckC57344
import CheckC65536
namespace Five
set_option maxRecDepth 12000
theorem okc : Part fc tablec 65965 0 65965 := (combine (combine (combine chunkC0 chunkC8192) (combine chunkC16384 chunkC24576)) (combine (combine chunkC32768 chunkC40960) (combine chunkC49152 (combine chunkC57344 chunkC65536))))
theorem upperc {h} (leg : History fc fc.root h) : score fc h ≤ 1073 := by
  have u := covered okc leg 65964 (by decide) (by decide +kernel)
  have e : price (tablec 65964) = 1074 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperc
end Five
