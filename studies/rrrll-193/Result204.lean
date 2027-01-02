import Best
import PairThreshold
import PairReserve
open WordAnt

namespace RoomBound

/-- Full prefix, including both endpoints. -/
theorem longer204 (x : Site) (d : Dir) (T : ℕ) (hT : T < 1017124846843) :
    reach RRRLL (blank 5 x d) T ≤ 204 :=
  Paired.prefixBound Frontier.verified Paired.safeBudget _ (fun _ => rfl) T hT

theorem room204 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 204 :=
  longer204 x d T (lt_of_le_of_lt hT (by decide))

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head205 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 205 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 204 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room204 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 205
  simp only [Corner,distInf] at *
  omega

end RoomBound


#print axioms RoomBound.longer204
#print axioms RoomBound.room204
#print axioms RoomBound.head205
