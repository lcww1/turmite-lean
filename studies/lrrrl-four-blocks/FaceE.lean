import CheckE0
import CheckE8192
import CheckE16384
import CheckE24576
namespace Four
set_option maxRecDepth 12000
theorem oke : Part fe tablee 30288 0 30288 := (combine (combine chunkE0 chunkE8192) (combine chunkE16384 chunkE24576))
theorem uppere {h} (leg : History fe fe.root h) : score fe h ≤ (240 : Int) := by
  have u := covered oke leg 30287 (by decide) (by decide +kernel)
  have e : price (tablee 30287) = 4336 := by decide +kernel
  rw [e] at u
  omega
#print axioms uppere
end Four
