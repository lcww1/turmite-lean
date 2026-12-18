import TurmiteLean.Highways.SingleRight.SecondPattern

/-!
# Symbolic execution of a complete block

Each right/left line checks a single read, turn, write and move. Each
square line gives the number of laps, the next three corners and headings,
then four old and four new colours in departure order. All reads are
checked by reduction against the initial paint and the preceding writes.
-/

namespace TurmiteLean.Highways.SingleRight.Second

private theorem snoc (k : Nat) :
    List.replicate (k+1) false = List.replicate k false ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    exact congrArg (false :: ·) ih

private theorem relabel {m : Nat} {s t : State} {v w : List Bool}
    (h : Trip m s t v area) (hw : v = w) : Trip m s t w area := hw ▸ h

local macro "bump" : tactic =>
  `(tactic| (unfold Bump; (try unfold predColour); (repeat' split) <;> omega))

local macro "bumps" : tactic =>
  `(tactic| (refine ⟨?_,?_,?_,?_⟩ <;> bump))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem execute {m : Nat} (d : Split m) :
    ∃ f : Tape, Trip m (seed d) ⟨(1,1),.east,f⟩ (block d) area ∧
      ∀ p ∈ area, f (diag p) = (seed d.flip).symbols p := by
  have ha := d.aa
  have hb := d.bb
  have hc := d.cc
  have t : Trip m (seed d) ⟨(0,0),.east,(seed d).symbols⟩ [] area :=
    ⟨rfl, rfl, by simp⟩
  have t := t.right (0,-1) .south (by decide) rfl rfl rfl
  have t := t.right (-1,-1) .west (by decide) rfl rfl rfl
  have t := t.right (-1,0) .north (by decide) rfl rfl rfl
  have t := t.left (-2,0) .west (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.right (-2,1) .north (by decide) rfl rfl rfl
  have t := t.left (-3,1) .west 0 1 (by decide) rfl rfl rfl (by bump)
  have t := t.left (-3,0) .south 0 1 (by decide) rfl rfl rfl (by bump)
  have t := t.right (-4,0) .west (by decide) rfl rfl rfl
  have t := t.square 2 (-4,-1) (-3,-1) (-3,0) .south .east .north
    (m-2) (m+1) (m-2) (m+1)   m 1 m 1
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-4,1) .north (by decide) rfl rfl rfl
  have t := t.square 1 (-5,1) (-5,0) (-4,0) .west .south .east
    (m-1) (m-1) (m-2) (m+1)   m m (m-1) 0
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-3,1) .east (by decide) rfl rfl rfl
  have t := t.square (m-1) (-3,2) (-4,2) (-4,1) .north .west .south
    1 0 0 (m+1)   m (m-1) (m-1) (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-3,0) .south (by decide) rfl rfl rfl
  have t := t.square (m-1) (-2,0) (-2,1) (-3,1) .east .north .west
    1 (m+1) 1 (m+1)   m (m-2) m (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-4,0) .west (by decide) rfl rfl rfl
  have t := t.left (-4,-1) .south 0 1 (by decide) rfl rfl rfl (by bump)
  have t := t.left (-3,-1) .east 1 2 (by decide) rfl rfl rfl (by bump)
  -- The first two variable pairs of square counts.
  have t := t.right (-3,-2) .south (by decide) rfl rfl rfl
  have t := t.square (d.a+2) (-2,-2) (-2,-1) (-3,-1) .east .north .west
    (d.A+1) (m+1) (m+1) (m+1)   m (d.a+1) (d.a+1) (d.a+1)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-4,-2) .west (by decide) rfl rfl rfl
  have t := t.square d.a (-4,-3) (-3,-3) (-3,-2) .south .east .north
    (d.A+1) (predColour m d.A) (d.A+3) (m+1)   (m-2) (predColour m (m-3)) m (predColour m d.a)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (-4,-3) .south (m-2) (m-1) (by decide) rfl rfl rfl (by bump)
  have t := t.left (-3,-3) .east (predColour m (m-3)) (m-3) (by decide) rfl rfl rfl (by bump)
  have t := t.right (-3,-4) .south (by decide) rfl rfl rfl
  have t := t.left (-2,-4) .east (m+1) 0 (by decide) rfl rfl rfl (by bump)
  have t := t.left (-2,-3) .north (d.B+1) (d.B+2) (by decide) rfl rfl rfl (by bump)
  have t := t.right (-1,-3) .east (by decide) rfl rfl rfl
  have t := t.square 2 (-1,-2) (-2,-2) (-2,-3) .north .west .south
    (m-2) (m-2) (d.a+1) (m+1)   m m (d.a+3) 1
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-1,-4) .south (by decide) rfl rfl rfl
  have t := t.square (d.b+1) (0,-4) (0,-3) (-1,-3) .east .north .west
    (d.B+1) 0 (m+1) (m+1)   m (d.b+1) d.b d.b
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-2,-4) .west (by decide) rfl rfl rfl
  have t := t.square d.b (-2,-5) (-1,-5) (-1,-4) .south .east .north
    (d.B+2) (predColour m d.B) (d.B+1) (m+1)   m (m-3) (m-1) (predColour m d.b)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-2,-3) .north (by decide) rfl rfl rfl
  have t := t.square (m-1) (-3,-3) (-3,-4) (-2,-4) .west .south .east
    1 (m+1) 0 (m+1)   m (m-2) (m-1) (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-1,-3) .east (by decide) rfl rfl rfl
  have t := t.left (-1,-2) .north d.b (d.b+1) (by decide) rfl rfl rfl (by bump)
  have t := t.right (0,-2) .east (by decide) rfl rfl rfl
  have t := t.square 2 (0,-1) (-1,-1) (-1,-2) .north .west .south
    (m-2) (m+1) (m+1) (m+1)   m 1 1 1
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (0,-3) .south (by decide) rfl rfl rfl
  have t := t.left (1,-3) .east d.b (d.b+1) (by decide) rfl rfl rfl (by bump)
  have t := t.left (1,-2) .north (m+1) 0 (by decide) rfl rfl rfl (by bump)
  have t := t.right (2,-2) .east (by decide) rfl rfl rfl
  have t := t.left (2,-1) .north (predColour m d.C) d.C (by decide) rfl rfl rfl (by bump)
  -- The last pair and the return to the translated entrance.
  have t := t.right (3,-1) .east (by decide) rfl rfl rfl
  have t := t.square m (3,0) (2,0) (2,-1) .north .west .south
    0 0 0 (m+1)   m m m (m-1)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (3,-2) .south (by decide) rfl rfl rfl
  have t := t.square d.c (4,-2) (4,-1) (3,-1) .east .north .west
    d.C 0 0 (m+1)   m d.c d.c (predColour m d.c)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (2,-2) .west (by decide) rfl rfl rfl
  have t := t.square d.c (2,-3) (3,-3) (3,-2) .south .east .north
    d.C (predColour m d.C) d.C (m+1)   m (m-1) m (predColour m d.c)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (2,-1) .north (by decide) rfl rfl rfl
  have t := t.left (1,-1) .west (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.right (1,0) .north (by decide) rfl rfl rfl
  have t := t.square (m-1) (0,0) (0,-1) (1,-1) .west .south .east
    0 (m+1) 1 (m+1)   (m-1) (m-2) m (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (0,0) .west (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.left (0,-1) .south (m-2) (m-1) (by decide) rfl rfl rfl (by bump)
  have t := t.right (-1,-1) .west (by decide) rfl rfl rfl
  have t := t.square (m-1) (-1,-2) (0,-2) (0,-1) .south .east .north
    1 1 (m+1) (m+1)   m m (m-2) (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (-1,0) .north (by decide) rfl rfl rfl
  have t := t.right (0,0) .east (by decide) rfl rfl rfl
  have t := t.left (0,1) .north (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.right (1,1) .east (by decide) rfl rfl rfl
  have t := t.square m (1,2) (0,2) (0,1) .north .west .south
    0 0 0 (m+1)   m m m (m-1)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  refine ⟨_, relabel t ?_, ?_⟩
  · simp only [block, gaps, encode, snoc, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil] <;> rfl
  · intro p hp
    simp only [area, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end TurmiteLean.Highways.SingleRight.Second
