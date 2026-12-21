import Tape
namespace Sweeper.Memory
set_option maxRecDepth 400000
set_option maxHeartbeats 45000000
theorem computed : ((test 20114).ok, (test 20114).last) = (true,1864) := by decide +kernel
end Sweeper.Memory
#print axioms Sweeper.Memory.computed
