import Result225
import FrontTrack
namespace WordAnt.Frontier
open Sharp Discount
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def reserves (l : List Row) := l.all enough

theorem initialFloor : blocks.all reserves = true := by decide +kernel
theorem discountFloor : Discount.extra.all reserves = true := by decide +kernel
theorem tighterFloor : Tighter.addition.all reserves = true := by decide +kernel
theorem interiorFloor : Interior.more.all reserves = true := by decide +kernel
end WordAnt.Frontier
