import Bridge
import Dispatch
namespace TurmiteLean.Highways.GrowingStrips.West
set_option maxRecDepth 131072
set_option maxHeartbeats 30000000

theorem entrance_verified : Entrance :=
  toEntry (a:=last.tape) route (by decide +kernel)

theorem from_blank : ¬TranslatedTail (fun t => (orbit word t).cell) :=
  no_highway entrance_verified

#print axioms entrance_verified
#print axioms from_blank
end TurmiteLean.Highways.GrowingStrips.West
