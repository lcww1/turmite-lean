import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound1 : residualOK ⟨0,3,1,1,11⟩ = true := by decide +kernel
end Four
