import Assembly
import Combine
open WordAnt

namespace WordAnt.Discount
theorem verified : Verified lookup := verifiedOf checked
end WordAnt.Discount

namespace RoomBound

/-- Full prefix, including both endpoints. -/
theorem longer (x : Site) (d : Dir) (T : ℕ) (hT : T < 1035481611433) :
    reach RRRLL (blank 5 x d) T ≤ 274 :=
  Discount.prefixBound Discount.verified _ (fun _ => rfl) T hT

theorem room274 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 274 :=
  longer x d T (lt_of_le_of_lt hT (by decide))

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head275 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 275 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 274 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room274 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 275
  simp only [Corner,distInf] at *
  omega

end RoomBound


#print axioms WordAnt.Discount.checked
#print axioms WordAnt.Discount.verified
#print axioms RoomBound.longer
#print axioms RoomBound.room274
#print axioms RoomBound.head275
