import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound8 : residualOK ⟨0,2,3,0,16⟩ = true := by decide +kernel
end Four
