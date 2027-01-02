import Best
import Horizon
open WordAnt

namespace RoomBound

/-- Any signed room height D+2 is excluded before its certified deadline.
The head may move one unit farther in either coordinate. -/
theorem allHorizons (D : ℕ) (x : Site) (d : Dir) (T : ℕ) (hT : T < Horizon.deadline (D+2)) :
    reach RRRLL (blank 5 x d) T ≤ D+1 ∧
    ∀ t ≤ T, distInf (run RRRLL (blank 5 x d) t).site x ≤ D+2 := by
  let s := blank 5 x d
  have bound := Horizon.prefixBound D Frontier.verified (blank 5 x d) (fun _ => rfl) T hT
  refine ⟨bound, ?_⟩
  intro t ht
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ D+1 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.mem_range.mpr (show t < T+1 by omega))).trans bound
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ D+2
  simp only [Corner,distInf] at *
  omega

set_option maxRecDepth 6000 in
theorem deadline195 : Horizon.deadline 195 = 1028095487193 := by decide +kernel

theorem longer194 (x : Site) (d : Dir) (T : ℕ) (hT : T < 1028095487193) :
    reach RRRLL (blank 5 x d) T ≤ 194 :=
  (allHorizons 193 x d T (by change T < Horizon.deadline 195; rwa [deadline195])).1

theorem room194 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 194 :=
  longer194 x d T (lt_of_le_of_lt hT (by decide))

theorem head195 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 195 :=
  (allHorizons 193 x d t (by
    change t < Horizon.deadline 195
    rw [deadline195]
    omega)).2 t le_rfl

end RoomBound
#print axioms RoomBound.allHorizons
#print axioms RoomBound.deadline195
#print axioms RoomBound.longer194
#print axioms RoomBound.room194
#print axioms RoomBound.head195
