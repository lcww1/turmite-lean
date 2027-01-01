import CheckF0
namespace Five
set_option maxRecDepth 12000
theorem okf : Part ff tablef 1974 0 1974 := chunkF0
theorem upperf {h} (leg : History ff ff.root h) : score ff h ≤ 0 := by
  have u := covered okf leg 1973 (by decide) (by decide +kernel)
  have e : price (tablef 1973) = 1 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperf
end Five
