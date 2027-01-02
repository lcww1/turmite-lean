import Result204
open WordAnt
#check RoomBound.room204
#check RoomBound.head205
#check RoomBound.longer204
#print axioms RoomBound.room204
#print axioms RoomBound.head205
#print axioms RoomBound.longer204
example (x : Site) (d : Dir) (t : ℕ) (h : t ≤ 10^12) :
    distInf (roomAt RRRLL (blank 5 x d) t) (roomAt RRRLL (blank 5 x d) 0) ≤ 204 :=
  (Finset.le_sup (f := fun u => distInf (roomAt RRRLL (blank 5 x d) u)
    (roomAt RRRLL (blank 5 x d) 0)) (Finset.self_mem_range_succ t)).trans
      (RoomBound.room204 x d t h)
