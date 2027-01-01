import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound6 : residualOK ⟨6,1,7,3,6⟩ = true := by decide +kernel
end Four
