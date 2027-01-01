import CheckC0
import CheckC8192
import CheckC16384
import CheckC24576
import CheckC32768
namespace Seven
set_option maxRecDepth 12000
theorem okc : Part fc tablec 34305 0 34305 := (combine (combine chunkC0 chunkC8192) (combine chunkC16384 (combine chunkC24576 chunkC32768)))
def bitsc : Nat := 0x1ff
theorem attainc {h} (leg : History fc fc.root h) : bitsc.testBit (score fc h) = true := by
  have u := covered okc leg 34304 (by decide) (by decide +kernel)
  have e : mask (tablec 34304) = bitsc := by decide +kernel
  rw [e] at u
  exact u
#print axioms attainc
end Seven
