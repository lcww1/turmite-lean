import InsideAssembly
import Gather
import Improved
open WordAnt

namespace WordAnt.Interior
open Discount
theorem verified : Verified lookup := verifiedOf Tighter.verified.safe checked
end WordAnt.Interior

namespace RoomBound

/-- Full prefix, including both endpoints. -/
theorem longer225 (x : Site) (d : Dir) (T : ℕ) (hT : T < 1003843074447) :
    reach RRRLL (blank 5 x d) T ≤ 225 :=
  Interior.prefixBound Interior.verified _ (fun _ => rfl) T hT

theorem room225 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 225 :=
  longer225 x d T (lt_of_le_of_lt hT (by decide))

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head226 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 226 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 225 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room225 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 226
  simp only [Corner,distInf] at *
  omega

end RoomBound


#print axioms WordAnt.Interior.checked
#print axioms WordAnt.Interior.verified
#print axioms RoomBound.longer225
#print axioms RoomBound.room225
#print axioms RoomBound.head226
