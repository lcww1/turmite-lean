import CheckB0
namespace Seven
set_option maxRecDepth 12000
theorem okb : Part fb tableb 3957 0 3957 := chunkB0
def bitsb : Nat := 0x3
theorem attainb {h} (leg : History fb fb.root h) : bitsb.testBit (score fb h) = true := by
  have u := covered okb leg 3956 (by decide) (by decide +kernel)
  have e : mask (tableb 3956) = bitsb := by decide +kernel
  rw [e] at u
  exact u
#print axioms attainb
end Seven
