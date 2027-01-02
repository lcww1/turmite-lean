import Result225
open WordAnt
#check RoomBound.room225
#check RoomBound.head226
#check RoomBound.longer225
#print axioms RoomBound.room225
#print axioms RoomBound.head226
#print axioms RoomBound.longer225
example (x : Site) (d : Dir) (t : ℕ) (h : t ≤ 10^12) :
    distInf (roomAt RRRLL (blank 5 x d) t) (roomAt RRRLL (blank 5 x d) 0) ≤ 225 :=
  (Finset.le_sup (f := fun u => distInf (roomAt RRRLL (blank 5 x d) u)
    (roomAt RRRLL (blank 5 x d) 0)) (Finset.self_mem_range_succ t)).trans
      (RoomBound.room225 x d t h)
