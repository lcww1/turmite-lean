import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound13 : residualOK ⟨5,2,6,0,6⟩ = true := by decide +kernel
end Four
