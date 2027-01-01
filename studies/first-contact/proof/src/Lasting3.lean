import IntervalsPaid
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
namespace PayAsRead
def b3t129 : Book := ⟨⟨(3,0),.E,[(0,[(0,18),(1,17),(-1,5),(2,5),(-2,2),(3,2)]),(1,[(0,15),(1,14),(-1,6),(2,5),(-2,2),(3,2)]),(-1,[(0,6),(-1,5),(2,5),(1,6),(-2,2),(3,2)]),(2,[(-1,6),(0,5),(1,4),(2,5),(-2,2),(3,2)]),(-2,[(-1,2),(-2,2),(3,2),(2,2)]),(3,[(-2,2),(-1,2),(0,2),(1,2),(2,2),(3,2)])],23,0,0⟩,1,[11, 3]⟩
theorem r3at129 : book 129 = b3t129 := by
  exact joined (n:=129) at0 (by decide +kernel)
def b3t169 : Book := ⟨⟨(-1,0),.W,[(0,[(0,24),(1,23),(-1,6),(2,6),(-2,2),(3,2)]),(1,[(0,20),(1,20),(-1,7),(2,7),(-2,2),(3,2)]),(-1,[(0,7),(-1,6),(2,6),(1,7),(-2,2),(3,2)]),(2,[(-1,7),(0,6),(1,6),(2,7),(-2,2),(3,2)]),(-2,[(-1,2),(-2,2),(3,2),(2,2)]),(3,[(-2,2),(-1,2),(0,3),(1,3),(2,2),(3,2)])],33,0,0⟩,0,[16, 4]⟩
theorem r3at169 : book 169 = b3t169 := by
  exact joined (n:=40) r3at129 (by decide +kernel)
theorem lasting3 (t : ℕ) : Covered 0 t := by
  have lo0 : 0 ≤ t := Nat.zero_le _
  by_cases lt129 : t < 129
  · exact between lo0 lt129 at0 r3at129 (by decide +kernel)
  have lo129 : 129 ≤ t := le_of_not_gt lt129
  by_cases lt169 : t < 169
  · exact between lo129 lt169 r3at129 r3at169 (by decide +kernel)
  have lo169 : 169 ≤ t := le_of_not_gt lt169
  exact closed lo169 r3at169 (by decide +kernel)
#print axioms lasting3
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
