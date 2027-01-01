import CheckB0
namespace Sixth
set_option maxRecDepth 12000
theorem okb : Part fb tableb 6000 0 6000 := chunkB0
def bitsb : Nat := 0x1
theorem attainb {h} (leg : History fb fb.root h) : bitsb.testBit (score fb h) = true := by
  have u := covered okb leg 5999 (by decide) (by decide +kernel)
  have e : mask (tableb 5999) = bitsb := by decide +kernel
  rw [e] at u
  exact u
#print axioms attainb
end Sixth
