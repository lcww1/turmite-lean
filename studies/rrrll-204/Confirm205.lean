import Best
open WordAnt
#check RoomBound.room205
#check RoomBound.head206
#check RoomBound.longer205
#print axioms RoomBound.room205
#print axioms RoomBound.head206
#print axioms RoomBound.longer205
example (x : Site) (d : Dir) (t : ℕ) (h : t ≤ 10^12) :
    distInf (roomAt RRRLL (blank 5 x d) t) (roomAt RRRLL (blank 5 x d) 0) ≤ 205 :=
  (Finset.le_sup (f := fun u => distInf (roomAt RRRLL (blank 5 x d) u)
    (roomAt RRRLL (blank 5 x d) 0)) (Finset.self_mem_range_succ t)).trans
      (RoomBound.room205 x d t h)
