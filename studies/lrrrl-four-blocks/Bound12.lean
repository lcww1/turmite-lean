import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound12 : residualOK ⟨4,2,7,0,11⟩ = true := by decide +kernel
end Four
