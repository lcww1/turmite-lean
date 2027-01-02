import NewAssembly
import NewThreshold
import Collect
open WordAnt

namespace WordAnt.Tighter
open Discount
theorem verified : Verified lookup := verifiedOf checked
end WordAnt.Tighter

namespace RoomBound

/-- Full prefix, including both endpoints. -/
theorem longer232 (x : Site) (d : Dir) (T : ℕ) (hT : T < 1012414748035) :
    reach RRRLL (blank 5 x d) T ≤ 232 :=
  Tighter.prefixBound Tighter.verified _ (fun _ => rfl) T hT

theorem room232 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 232 :=
  longer232 x d T (lt_of_le_of_lt hT (by decide))

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head233 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 233 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 232 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room232 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 233
  simp only [Corner,distInf] at *
  omega

end RoomBound


#print axioms WordAnt.Tighter.checked
#print axioms WordAnt.Tighter.verified
#print axioms RoomBound.longer232
#print axioms RoomBound.room232
#print axioms RoomBound.head233
