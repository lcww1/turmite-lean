import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound3 : residualOK ⟨2,3,3,1,16⟩ = true := by decide +kernel
end Four
