import CheckA0
namespace Pair
set_option maxRecDepth 12000
theorem oka : Part fa tablea 1655 0 1655 := chunkA0
theorem possiblea {h} (leg : History fa fa.root h) :
    score fa h ∈ [2, 10, 13] := by
  have u := covered oka leg 1654 (by decide) (by decide +kernel)
  have e : options (tablea 1654) = [2, 10, 13] := by decide +kernel
  rwa [e] at u
#print axioms possiblea
end Pair
