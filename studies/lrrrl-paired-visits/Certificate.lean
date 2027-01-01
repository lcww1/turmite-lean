import Check0
import Check6000
import Check12000
import Check18000
import Check24000
import Check30000
namespace PairLaw
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem checked : Part tab 33391 0 33391 := (combine (combine chunk0 (combine chunk6000 chunk12000)) (combine chunk18000 (combine chunk24000 chunk30000)))
#print axioms checked
end PairLaw
