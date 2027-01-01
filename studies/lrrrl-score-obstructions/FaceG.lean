import CheckG0
import CheckG8192
import CheckG16384
import CheckG24576
import CheckG32768
import CheckG40960
import CheckG49152
namespace Five
set_option maxRecDepth 12000
theorem okg : Part fg tableg 49222 0 49222 := (combine (combine chunkG0 (combine chunkG8192 chunkG16384)) (combine (combine chunkG24576 chunkG32768) (combine chunkG40960 chunkG49152)))
theorem upperg {h} (leg : History fg fg.root h) : score fg h ≤ 5 := by
  have u := covered okg leg 49221 (by decide) (by decide +kernel)
  have e : price (tableg 49221) = 6 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperg
end Five
