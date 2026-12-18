import TurmiteLean.Highways.SingleRight.LocalTransfer

/-! Reuse an entire translated or rotated square-walk segment. The
source alone determines the required patch. No comparison of global
tapes or of the trajectories leading to the two starting poses is needed. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Window

local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight

variable {m o p n : Nat} {x y : Grid} {F : Frame} {A : Cell → Prop}

structure Pose (F : Frame) (o p : Nat) (x y : Grid) : Prop where
  heading : y.h = F.dir x.h
  head : corner y p y.h = F.place (corner x o x.h)

def Agree (m o p : Nat) (F : Frame) (A : Cell → Prop) (x y : Grid) :=
  ∀ q, A q → dist m p y (F.place q) = dist m o x q

/-- All corners examined during the next n completed rights. -/
def covers (m o : Nat) (A : Cell → Prop) : Nat → Grid → Prop
  | 0, _ => True
  | i+1, z => (∀ h, A (corner z o h)) ∧ covers m o A i (advance m z)

private theorem left (F : Frame) (h : Side) : L (F.dir h) = F.dir (L h) :=
  F.turn .left h

private theorem right (F : Frame) (h : Side) : R (F.dir h) = F.dir (R h) :=
  F.turn .right h

private theorem allDirs (P : Side → Prop) (h : Side)
    (a : P h) (b : P (L h)) (c : P (L (L h))) (d : P (L (L (L h)))) :
    ∀ e, P e := by
  intro e
  cases h <;> cases e <;> first | exact a | exact b | exact c | exact d

theorem Pose.corners (pose : Pose F o p x y) :
    ∀ h, corner y p (F.dir h) = F.place (corner x o h) := by
  let P := fun h => corner y p (F.dir h) = F.place (corner x o h)
  have start : P x.h := by simpa only [P,← pose.heading] using pose.head
  have next (h : Side) (e : P h) : P (L h) := by
    unfold P at *
    rw [← left,← corner_step,← corner_step,e,left,F.move]
  have b := next _ start
  have c := next _ b
  exact allDirs P x.h start b c (next _ c)

private theorem ordered_eq (m o p : Nat) (x y : Grid) (F : Frame) (h : Side) :
    order (F.dir h) (corners m y) = order h (corners m x) ↔
    ∀ e, dist m p y (corner y p (F.dir e)) = dist m o x (corner x o e) := by
  obtain ⟨a,b,c,d⟩ := ordered m o x h
  obtain ⟨a',b',c',d'⟩ := ordered m p y (F.dir h)
  simp only [left] at b' c' d'
  constructor
  · intro eq
    refine allDirs _ h ?_ ?_ ?_ ?_ <;> simp only [a',b',c',d',a,b,c,d,eq]
  · intro cells
    have ea := cells h
    have eb := cells (L h)
    have ec := cells (L (L h))
    have ed := cells (L (L (L h)))
    simp only [a',b',c',d',a,b,c,d] at ea eb ec ed
    have ext4 (a b : Four) (p : a.a = b.a) (q : a.b = b.b)
        (r : a.c = b.c) (s : a.d = b.d) : a = b := by
      cases a; cases b; simp_all only
    exact ext4 _ _ ea eb ec ed

theorem matchView (pose : Pose F o p x y) (same : Agree m o p F A x y)
    (cover : ∀ h, A (corner x o h)) : view m y = view m x := by
  unfold view
  rw [pose.heading]
  apply (ordered_eq m o p x y F x.h).mpr
  intro e
  rw [pose.corners]
  exact same _ (cover e)

private theorem rotated (F : Frame) (s : Nat) (h : Side) (v : Four) :
    let a := sweep s h v
    sweep s (F.dir h) v = ⟨F.dir a.heading,a.vals,a.moves⟩ := by
  obtain ⟨i,w⟩ := Interval.winner v
  rw [Interval.compute w,Interval.compute w]
  cases i <;> simp [Interval.formula,left]

private theorem surj (F : Frame) (h : Side) : ∃ k, F.dir k = h := by
  cases F with
  | mk base dir =>
    cases dir <;> cases h <;>
      first | exact ⟨.north,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.west,rfl⟩

private theorem updated (pose : Pose F o p x y) (same : Agree m o p F A x y)
    (hm : m+1 < 4096) (r s : Result) (b : r.vals.bound m) (e : s.vals = r.vals) :
    Agree m o p F A (place m x r) (place m y s) := by
  have b' : s.vals.bound m := e.symm ▸ b
  intro q h
  by_cases hit : ∃ k, q = corner x o k
  · obtain ⟨k,rfl⟩ := hit
    rw [← pose.corners]
    have eq : order (F.dir x.h) (corners m (place m y s)) =
        order x.h (corners m (place m x r)) := by
      rw [← pose.heading,placed y hm b',placed x hm b,e]
    exact (ordered_eq m o p _ _ F x.h).mp eq k
  · have miss : ∀ k, q ≠ corner x o k := fun k h => hit ⟨k,h⟩
    have miss' : ∀ k, F.place q ≠ corner y p k := by
      intro k
      obtain ⟨j,rfl⟩ := surj F k
      rw [pose.corners,Ne,F.inj]
      exact miss j
    rw [untouched hm b' _ miss',untouched hm b _ miss]
    exact same q h

private theorem hopPose (pose : Pose F o p x y) (ox : (hop x).ok = true)
    (oy : (hop y).ok = true) : Pose F o p (hop x) (hop y) := by
  have one (a : Grid) (i : Nat) (h : (hop a).ok = true) :
      (hop a).h = R a.h ∧
      corner (hop a) i (hop a).h = neighbour (corner a i a.h) (R a.h) :=
    ⟨congrArg State.heading (hop_state 0 i h),congrArg State.cell (hop_state 0 i h)⟩
  constructor
  · rw [(one y p oy).1,(one x o ox).1,pose.heading,right]
  · rw [(one y p oy).2,(one x o ox).2,pose.head,pose.heading,right,F.move]

private theorem step (hm : m+1 < 4096) (vx : Valid m o x)
    (pose : Pose F o p x y) (same : Agree m o p F A x y)
    (cover : ∀ h, A (corner x o h)) (ox : (advance m x).ok = true)
    (oy : (advance m y).ok = true) :
    Pose F o p (advance m x) (advance m y) ∧
    Agree m o p F A (advance m x) (advance m y) ∧
    (advance m y).clock+x.clock = (advance m x).clock+y.clock := by
  let r := sweep (m+1) x.h (view m x)
  let s := sweep (m+1) y.h (view m y)
  have e : s = ⟨F.dir r.heading,r.vals,r.moves⟩ := by
    unfold s
    rw [matchView pose same cover,pose.heading,rotated]
  have eq : s.vals = r.vals := by rw [e]
  have head : s.heading = F.dir r.heading := by rw [e]
  have pos : Pose F o p (place m x r) (place m y s) := by
    refine ⟨head,?_⟩
    change corner y p s.heading = F.place (corner x o r.heading)
    rw [head,pose.corners]
  refine ⟨hopPose pos ox oy,?_,?_⟩
  · intro q h
    unfold advance
    rw [hop_dist,hop_dist]
    exact updated pose same hm r s (sweep_bound (view_bound vx) true) eq q h
  · unfold advance
    rw [hop_clock,hop_clock]
    change y.clock+s.moves+1+x.clock = x.clock+r.moves+1+y.clock
    rw [e]
    dsimp
    omega

def mapped (F : Frame) (A : Cell → Prop) (q : Cell) : Prop :=
  ∃ r, A r ∧ F.place r = q

/-- Outside the examined patch the complete input distance field
survives unchanged, even where a cell has been visited in the past. -/
theorem outside (hm : m+1 < 4096) (vx : Exact m o x) (cover : covers m o A n x)
    (ox : (iterate m n x).ok = true) (q : Cell) (away : ¬ A q) :
    dist m o (iterate m n x) q = dist m o x q := by
  induction n generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [covers] at cover
    rw [iterate] at ox ⊢
    rw [ih (vx.advanced hm (ok_before ox)) cover.2 ox]
    unfold advance
    rw [hop_dist]
    refine untouched hm (sweep_bound (view_bound vx.valid) true) q ?_
    intro h eq
    exact away (eq.symm ▸ cover.1 h)

/-- A sufficient left-column margin at the beginning of the target
window avoids any hypothesis about a completed target computation. -/
theorem copy (hm : m+1 < 4096) (vx : Exact m o x) (vy : Exact m p y)
    (pose : Pose F o p x y) (same : Agree m o p F A x y)
    (cover : covers m o A n x) (ox : (iterate m n x).ok = true)
    (oy : y.ok = true) (room : n ≤ y.x) :
    (iterate m n y).ok = true ∧ covers m p (mapped F A) n y ∧
    Pose F o p (iterate m n x) (iterate m n y) ∧
    Agree m o p F A (iterate m n x) (iterate m n y) ∧
    (iterate m n y).clock+x.clock = (iterate m n x).clock+y.clock := by
  induction n generalizing x y with
  | zero => exact ⟨oy,trivial,pose,same,Nat.add_comm _ _⟩
  | succ i ih =>
    rw [covers] at cover
    rw [iterate] at ox
    have good : (advance m y).ok = true ∧ i ≤ (advance m y).x := by
      unfold advance
      cases h : (paint m (Nat.succ m) y).h <;>
        simp only [hop,h] <;> simp [paint,place,oy,Nat.ble_eq] <;> omega
    have ok := ok_before ox
    obtain ⟨pos,matchCells,tm⟩ := step hm vx.valid pose same cover.1 ok good.1
    obtain ⟨a,b,c,d,t⟩ := ih (vx.advanced hm ok) (vy.advanced hm good.1)
      pos matchCells cover.2 ox good.1 good.2
    simp only [iterate,covers]
    refine ⟨a,⟨?_,b⟩,c,d,by omega⟩
    intro h
    obtain ⟨k,rfl⟩ := surj F h
    exact ⟨_,cover.1 k,(pose.corners k).symm⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Window
