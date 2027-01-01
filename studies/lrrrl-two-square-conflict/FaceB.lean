import CheckB0
namespace Pair
set_option maxRecDepth 12000
theorem okb : Part fb tableb 1512 0 1512 := chunkB0
theorem possibleb {h} (leg : History fb fb.root h) :
    score fb h ∈ [1, 10, 14] := by
  have u := covered okb leg 1511 (by decide) (by decide +kernel)
  have e : options (tableb 1511) = [1, 10, 14] := by decide +kernel
  rwa [e] at u
#print axioms possibleb
end Pair
