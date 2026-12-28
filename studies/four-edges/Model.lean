import Frontier

/- At the first crossing, a drift of one layer forces the *next* record exactly
one period later. The first copy records the relative turns. The second copy
must respect all writes left in the originally fresh half-plane. -/
namespace TurmiteLean.Highways.Islands
open Memory Excursions Short
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Frame where
  z : Cell
  d : Side
  f : Cell → Nat

def Frame.after (q : Frame) (r : Rotor) : Frame :=
  let e := Parity.turn r q.d
  ⟨neighbour q.z e, e, if q.z.1 < 0 then q.f else
   fun b => if b = q.z then (q.f q.z + 1)%16 else q.f b⟩

def accepts (q : Frame) : List Rotor → Bool
  | [] => true
  | r :: rs => (decide (q.z.1 < 0) || decide (letter rule (q.f q.z) = r)) &&
      accepts (q.after r) rs

def possible : Nat → Frame → List Rotor → Bool
  | 0,q,rev => decide (q.z.1=1) && decide (q.d=.east) && accepts q rev.reverse
  | n+1,q,rev =>
    if q.z.1 ≥ 1 ∨ 2*(1-q.z.1) > (n:Int)+2 then false
    else if q.z.1 < 0 then
      possible n (q.after .left) (.left::rev) || possible n (q.after .right) (.right::rev)
    else
      let r := letter rule (q.f q.z)
      possible n (q.after r) (r::rev)

def first : Frame := ⟨(0,0), .east, fun _ => 0⟩
end TurmiteLean.Highways.Islands

