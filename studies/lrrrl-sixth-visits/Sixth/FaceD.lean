import CheckD0
namespace Sixth
set_option maxRecDepth 12000
theorem okd : Part fd tabled 1125 0 1125 := chunkD0
def bitsd : Nat := 0x3
theorem attaind {h} (leg : History fd fd.root h) : bitsd.testBit (score fd h) = true := by
  have u := covered okd leg 1124 (by decide) (by decide +kernel)
  have e : mask (tabled 1124) = bitsd := by decide +kernel
  rw [e] at u
  exact u
#print axioms attaind
end Sixth
