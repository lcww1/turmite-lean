import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound7 : residualOK ⟨6,3,7,1,6⟩ = true := by decide +kernel
end Four
