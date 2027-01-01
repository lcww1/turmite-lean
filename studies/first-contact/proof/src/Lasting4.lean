import IntervalsPaid
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
namespace PayAsRead
def b4t368 : Book := ⟨⟨(0,4),.S,[(0,[(0,41),(1,39),(-1,12),(2,11),(-2,5),(3,6),(-3,2),(4,2)]),(1,[(0,36),(1,36),(-1,13),(2,13),(-2,5),(3,5),(-3,2),(4,2)]),(-1,[(0,13),(-1,12),(2,9),(1,11),(-2,5),(3,4),(-3,2),(4,2)]),(2,[(-1,13),(0,11),(1,11),(2,13),(-2,5),(3,5),(-3,2),(4,2)]),(-2,[(-1,5),(-2,5),(3,2),(2,2),(0,2),(-3,2)]),(3,[(-2,5),(-1,5),(0,5),(1,5),(2,5),(3,5),(-3,2),(4,2)]),(-3,[(0,2),(-1,2),(-2,2),(-3,2)]),(4,[(-3,2),(-2,2),(-1,2),(0,2),(1,2),(2,2),(3,2),(4,2)])],59,0,0⟩,3,[29, 9, 1]⟩
theorem r4at368 : book 368 = b4t368 := by
  exact joined (n:=368) at0 (by decide +kernel)
def b4t604 : Book := ⟨⟨(0,2),.S,[(0,[(0,63),(1,59),(-1,20),(2,17),(-2,7),(3,10),(-3,2),(4,5),(5,2)]),(1,[(0,55),(1,55),(-1,20),(2,21),(-2,7),(3,8),(-3,2),(4,3),(5,2)]),(-1,[(0,22),(-1,20),(2,15),(1,18),(-2,7),(3,8),(-3,2),(4,5),(5,2)]),(2,[(-1,20),(0,16),(1,16),(2,20),(-2,7),(3,7),(-3,2),(4,2)]),(-2,[(-1,8),(-2,7),(3,6),(2,6),(0,6),(-3,2),(1,5),(4,3),(5,2)]),(3,[(-2,7),(-1,7),(0,7),(1,7),(2,7),(3,7),(-3,2),(4,2)]),(-3,[(0,3),(-1,3),(-2,2),(-3,2),(4,2),(3,2),(2,2),(1,2)]),(4,[(-3,2),(-2,2),(-1,2),(0,2),(1,2),(2,2),(3,2),(4,2)])],91,4,0⟩,0,[45, 21, 5, 1]⟩
theorem r4at604 : book 604 = b4t604 := by
  exact joined (n:=236) r4at368 (by decide +kernel)
theorem lasting4 (t : ℕ) : Covered 1 t := by
  have lo0 : 0 ≤ t := Nat.zero_le _
  by_cases lt368 : t < 368
  · exact between lo0 lt368 at0 r4at368 (by decide +kernel)
  have lo368 : 368 ≤ t := le_of_not_gt lt368
  by_cases lt604 : t < 604
  · exact between lo368 lt604 r4at368 r4at604 (by decide +kernel)
  have lo604 : 604 ≤ t := le_of_not_gt lt604
  exact closed lo604 r4at604 (by decide +kernel)
#print axioms lasting4
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
