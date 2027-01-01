import CheckB0
namespace Six
set_option maxRecDepth 12000
theorem okb : Part fb tableb 3968 0 3968 := chunkB0
def bitsb : Nat := 0x3
theorem attainb {h} (leg : History fb fb.root h) : bitsb.testBit (score fb h) = true := by
  have u := covered okb leg 3967 (by decide) (by decide +kernel)
  have e : mask (tableb 3967) = bitsb := by decide +kernel
  rw [e] at u
  exact u
#print axioms attainb
end Six
