import CheckA0
namespace Five
set_option maxRecDepth 12000
theorem oka : Part fa tablea 1850 0 1850 := chunkA0
theorem uppera {h} (leg : History fa fa.root h) : score fa h ≤ 100 := by
  have u := covered oka leg 1849 (by decide) (by decide +kernel)
  have e : price (tablea 1849) = 101 := by decide +kernel
  rw [e] at u
  omega
#print axioms uppera
end Five
