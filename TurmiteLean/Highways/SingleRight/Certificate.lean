import TurmiteLean.Highways.SingleRight.Pattern

/-!
# Symbolic execution of a complete block

Each right/left line checks a single read, turn, write and move. Each
square line gives the number of laps, the next three corners and headings,
then four old and four new colours in departure order. All reads are
checked by reduction against the initial paint and the preceding writes.
-/

namespace TurmiteLean.Highways.SingleRight

private theorem snoc (k : Nat) :
    List.replicate (k+1) false = List.replicate k false ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    exact congrArg (false :: ·) ih

private theorem Trip.relabel {m : Nat} {s t : State} {v w : List Bool}
    (h : Trip m s t v) (hw : v = w) : Trip m s t w := hw ▸ h

local macro "bump" : tactic =>
  `(tactic| (unfold Bump; (try unfold predColour); (repeat' split) <;> omega))

local macro "bumps" : tactic =>
  `(tactic| (refine ⟨?_,?_,?_,?_⟩ <;> bump))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem execute {m : Nat} (d : Split m) :
    ∃ f : Tape, Trip m (seed d) ⟨(1,1),.west,f⟩ (block d) ∧
      ∀ p ∈ patch, f (diag p) = (seed d.flip).symbols p := by
  have ha := d.aa
  have hb := d.bb
  have hc := d.cc
  have t : Trip m (seed d) ⟨(0,0),.west,(seed d).symbols⟩ [] :=
    ⟨rfl, rfl, by simp⟩
  have t := t.right (0,1) .north (by decide) rfl rfl rfl
  have t := t.right (1,1) .east (by decide) rfl rfl rfl
  have t := t.square 1 (1,2) (0,2) (0,1) .north .west .south
    (d.C+2) (m-1) (m-1) (m+1)   (d.C+3) m m 0
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (1,2) .north (d.C+3) (d.C+4) (by decide) rfl rfl rfl (by bump)
  have t := t.right (2,2) .east (by decide) rfl rfl rfl
  have t := t.left (2,3) .north (m+1) 0 (by decide) rfl rfl rfl (by bump)
  have t := t.right (3,3) .east (by decide) rfl rfl rfl
  have t := t.left (3,4) .north (predColour m d.A) d.A (by decide) rfl rfl rfl (by bump)
  -- The three squares by the top right corner.
  have t := t.right (4,4) .east (by decide) rfl rfl rfl
  have t := t.square m (4,5) (3,5) (3,4) .north .west .south
    0 0 0 (m+1)   m m m (m-1)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (4,3) .south (by decide) rfl rfl rfl
  have t := t.square d.a (5,3) (5,4) (4,4) .east .north .west
    d.A 0 0 (m+1)   m d.a d.a (predColour m d.a)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (3,3) .west (by decide) rfl rfl rfl
  have t := t.square d.a (3,2) (4,2) (4,3) .south .east .north
    d.A (predColour m d.A) d.A (m+1)   m (m-1) m (predColour m d.a)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (3,4) .north (by decide) rfl rfl rfl
  have t := t.left (2,4) .west (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.right (2,5) .north (by decide) rfl rfl rfl
  have t := t.left (1,5) .west 0 1 (by decide) rfl rfl rfl (by bump)
  have t := t.left (1,4) .south 0 1 (by decide) rfl rfl rfl (by bump)
  -- Cross the upper strip and return through the centre.
  have t := t.right (0,4) .west (by decide) rfl rfl rfl
  have t := t.square 2 (0,3) (1,3) (1,4) .south .east .north
    (m-2) (m+1) (m-2) (m+1)   m 1 m 1
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (0,5) .north (by decide) rfl rfl rfl
  have t := t.square 1 (-1,5) (-1,4) (0,4) .west .south .east
    (m-1) (m-1) (m-2) (m+1)   m m (m-1) 0
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (1,5) .east (by decide) rfl rfl rfl
  have t := t.square (m-1) (1,6) (0,6) (0,5) .north .west .south
    1 0 0 (m+1)   m (m-1) (m-1) (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (1,4) .south (by decide) rfl rfl rfl
  have t := t.square (m-1) (2,4) (2,5) (1,5) .east .north .west
    1 (m+1) 1 (m+1)   m (m-2) m (m-2)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (0,4) .west (by decide) rfl rfl rfl
  have t := t.left (0,3) .south 0 1 (by decide) rfl rfl rfl (by bump)
  have t := t.left (1,3) .east 1 2 (by decide) rfl rfl rfl (by bump)
  have t := t.right (1,2) .south (by decide) rfl rfl rfl
  have t := t.square m (2,2) (2,3) (1,3) .east .north .west
    (m+1) 0 (m+1) (m+1)   (m-1) m (m-1) (m-1)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (2,2) .east (m-1) m (by decide) rfl rfl rfl (by bump)
  have t := t.right (2,1) .south (by decide) rfl rfl rfl
  have t := t.square 1 (3,1) (3,2) (2,2) .east .north .west
    (d.C+1) d.B (m-1) (m+1)   (d.C+2) (d.B+1) m 0
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (3,1) .east (d.C+2) (d.C+3) (by decide) rfl rfl rfl (by bump)
  have t := t.left (3,2) .north (d.B+1) (d.B+2) (by decide) rfl rfl rfl (by bump)
  -- The bottom strip leaves the new head at (1,1), facing west.
  have t := t.right (4,2) .east (by decide) rfl rfl rfl
  have t := t.right (4,1) .south (by decide) rfl rfl rfl
  have t := t.square (d.b+1) (5,1) (5,2) (4,2) .east .north .west
    (d.B+1) 0 0 (m+1)   m (d.b+1) (d.b+1) d.b
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (3,1) .west (by decide) rfl rfl rfl
  have t := t.square d.b (3,0) (4,0) (4,1) .south .east .north
    (d.B+2) (predColour m d.B) (d.B+1) (m+1)   m (m-3) (m-1) (predColour m d.b)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.right (3,2) .north (by decide) rfl rfl rfl
  have t := t.square (d.c+1) (2,2) (2,1) (3,1) .west .south .east
    (m+1) 0 (d.C+3) (m+1)   d.c (d.c+1) m d.c
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  have t := t.left (2,2) .west d.c (d.c+1) (by decide) rfl rfl rfl (by bump)
  have t := t.left (2,1) .south (d.c+1) (d.c+2) (by decide) rfl rfl rfl (by bump)
  have t := t.right (1,1) .west (by decide) rfl rfl rfl
  have t := t.square d.c (1,0) (2,0) (2,1) .south .east .north
    (d.C+4) (predColour m d.C) d.C (m+1)   m (predColour m (m-4)) (m-4) (predColour m d.c)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨rfl,rfl,rfl,rfl⟩ (by bumps)
  refine ⟨_, t.relabel ?_, ?_⟩
  · simp only [block, gaps, encode, snoc, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil] <;> rfl
  · intro p hp
    simp only [patch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end TurmiteLean.Highways.SingleRight
