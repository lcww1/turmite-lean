import Residual
namespace Four
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem bound11 : residualOK ⟨3,2,4,0,16⟩ = true := by decide +kernel
end Four
