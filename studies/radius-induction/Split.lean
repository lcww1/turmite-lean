import Search

namespace TurmiteLean.Highways.Radius
open Short
abbrev Node (k : Nat) (x y : Int) (d : Side) (l : Trace) :=
  close LRL 3 k (x,y) d l=true
def edge (k : Nat) (x y : Int) (d : Side) (l : Trace) (c : Nat) :=
  let v := Parity.turn (Memory.letter LRL c) d
  close LRL 3 k (neighbour (x,y) v) v (((x,y),(c+1)%3)::l)

theorem one (k : Nat) (x y : Int) (d : Side) (l : Trace) (c : Nat)
    (why : choices LRL 3 (x,y) l = [c])
    (e : edge k x y d l c = true) : Node (k+1) x y d l := by
  unfold Node
  rw [close]
  split
  · rfl
  rw [why,List.all_cons,List.all_nil,Bool.and_true]
  exact e

theorem three (k : Nat) (x y : Int) (d : Side) (l : Trace)
    (why : choices LRL 3 (x,y) l=[0,1,2])
    (u : edge k x y d l 0=true) (v : edge k x y d l 1=true) (z : edge k x y d l 2=true) :
    Node (k+1) x y d l := by
  unfold Node
  rw [close]
  split
  · rfl
  simp only [why,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨u,v,z⟩

end TurmiteLean.Highways.Radius
