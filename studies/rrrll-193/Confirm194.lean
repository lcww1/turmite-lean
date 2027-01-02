import Result194
open WordAnt
#check RoomBound.room194
#check RoomBound.head195
#check RoomBound.longer194
#print axioms RoomBound.room194
#print axioms RoomBound.head195
#print axioms RoomBound.longer194
example (x : Site) (d : Dir) (t : ℕ) (h : t ≤ 10^12) :
    distInf (roomAt RRRLL (blank 5 x d) t) (roomAt RRRLL (blank 5 x d) 0) ≤ 194 :=
  (Finset.le_sup (f := fun u => distInf (roomAt RRRLL (blank 5 x d) u)
    (roomAt RRRLL (blank 5 x d) 0)) (Finset.self_mem_range_succ t)).trans
      (RoomBound.room194 x d t h)
