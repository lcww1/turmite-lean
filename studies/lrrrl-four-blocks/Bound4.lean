import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound4 : residualOK ⟨4,1,5,3,11⟩ = true := by decide +kernel
end Four
