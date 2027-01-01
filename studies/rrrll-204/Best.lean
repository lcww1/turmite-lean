import FrontAssembly
import Together
import Result225
open WordAnt

namespace WordAnt.Frontier
open Discount
theorem verified : Verified lookup := verifiedOf Interior.verified.safe checked
end WordAnt.Frontier

namespace RoomBound

/-- Full prefix, including both endpoints. -/
theorem longer205 (x : Site) (d : Dir) (T : ℕ) (hT : T < 1097829111227) :
    reach RRRLL (blank 5 x d) T ≤ 205 :=
  Frontier.prefixBound Frontier.verified _ (fun _ => rfl) T hT

theorem room205 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 205 :=
  longer205 x d T (lt_of_le_of_lt hT (by decide))

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head206 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 206 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 205 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room205 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 206
  simp only [Corner,distInf] at *
  omega

end RoomBound


#print axioms WordAnt.Frontier.checked
#print axioms WordAnt.Frontier.verified
#print axioms RoomBound.longer205
#print axioms RoomBound.room205
#print axioms RoomBound.head206
