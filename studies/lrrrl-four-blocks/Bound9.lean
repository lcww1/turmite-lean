import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound9 : residualOK ⟨1,2,2,0,11⟩ = true := by decide +kernel
end Four
