import CheckH0
namespace Four
set_option maxRecDepth 12000
theorem okh : Part fh tableh 1107 0 1107 := chunkH0
theorem upperh {h} (leg : History fh fh.root h) : score fh h ≤ (-2 : Int) := by
  have u := covered okh leg 1106 (by decide) (by decide +kernel)
  have e : price (tableh 1106) = 4094 := by decide +kernel
  rw [e] at u
  omega
#print axioms upperh
end Four
