import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound2 : residualOK ⟨2,1,3,3,16⟩ = true := by decide +kernel
end Four
