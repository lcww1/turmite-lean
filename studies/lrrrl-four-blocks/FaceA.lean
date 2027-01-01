import CheckA0
import CheckA8192
import CheckA16384
import CheckA24576
namespace Four
set_option maxRecDepth 12000
theorem oka : Part fa tablea 30288 0 30288 := (combine (combine chunkA0 chunkA8192) (combine chunkA16384 chunkA24576))
theorem uppera {h} (leg : History fa fa.root h) : score fa h ≤ (158 : Int) := by
  have u := covered oka leg 30287 (by decide) (by decide +kernel)
  have e : price (tablea 30287) = 4254 := by decide +kernel
  rw [e] at u
  omega
#print axioms uppera
end Four
