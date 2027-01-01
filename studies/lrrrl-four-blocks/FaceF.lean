import CheckF0
import CheckF8192
namespace Four
set_option maxRecDepth 12000
theorem okf : Part ff tablef 8601 0 8601 := (combine chunkF0 chunkF8192)
theorem upperf {h} (leg : History ff ff.root h) : score ff h ≤ (117 : Int) := by
  have u := covered okf leg 8600 (by decide) (by decide +kernel)
  have e : price (tablef 8600) = 4213 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperf
end Four
