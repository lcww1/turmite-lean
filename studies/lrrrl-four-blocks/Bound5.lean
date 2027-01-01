import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound5 : residualOK ⟨4,3,5,1,11⟩ = true := by decide +kernel
end Four
