import TurmiteLean.Parity.SpatialCancellation

/-! A local obstruction to deducing an area bound from predecessor switching
alone. In each round every slot is served once, by a family of disjoint unit
squares. These rounds are not laps of one ant. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Strip

def receiver (j : Int) : Cell := (0,2*j)
def supplier (j : Int) : Cell := (0,2*j+1)

/-- All receivers and suppliers advance through the four phases together.
The incoming heading at a receiver is the common outgoing heading of the
suppliers. -/
def feed (s : Symbol) : Side := turn (rotorOf s) .east

def sourceIndex (s : Symbol) (j : Int) : Int :=
  if rotorOf s = .left then j-1 else j

/-- The midpoint between j and j+1 alternates between feeding those two
receivers in pairs. Both receivers always turn west. -/
theorem switch (s : Symbol) (even : parity s = 0) (j : Int) :
    feed (s+1) = feed s ∧ feed (s+1+1) = (feed s).opposite ∧
    feed (s+1+1+1) = (feed s).opposite ∧
    neighbour (supplier (sourceIndex s j)) (feed s) = receiver j ∧
    turn (rotorOf s) (feed s) = .west ∧
    ((neighbour (supplier j) (feed s) = receiver j ∧
      neighbour (supplier j) (feed (s+1+1)) = receiver (j+1)) ∨
     (neighbour (supplier j) (feed s) = receiver (j+1) ∧
      neighbour (supplier j) (feed (s+1+1)) = receiver j)) := by
  have flip : feed (s+1) = feed s ∧ feed (s+1+1) = (feed s).opposite ∧
      feed (s+1+1+1) = (feed s).opposite := by revert s; decide
  refine ⟨flip.1,flip.2.1,flip.2.2,?_⟩
  rw [flip.2.1]
  cases r : rotorOf s <;>
    simp [sourceIndex,r,feed,turn,turnLeft,turnRight,receiver,supplier,neighbour,Side.opposite] <;>
    omega

/-- The surrounding turns also fit locally. Starting on the right, go
west, turn to the other row, return east to the supplier and feed the
original receiver. The supplier map j ↦ sourceIndex s j is injective. -/
theorem square (s : Symbol) (j : Int) :
    let r := rotorOf s
    let x := receiver j
    let y := neighbour x .west
    let z := neighbour y (turn r .west)
    turn r (feed s) = .west ∧ turn r (turn r .west) = .east ∧
    neighbour z .east = supplier (sourceIndex s j) ∧
    neighbour (supplier (sourceIndex s j)) (feed s) = x ∧
    ∀ i, sourceIndex s i = sourceIndex s j → i = j := by
  dsimp only
  cases r : rotorOf s <;>
    simp [sourceIndex,r,feed,turn,turnLeft,turnRight,receiver,supplier,neighbour] <;>
    omega

/-- Project the parallel rounds onto a finite interval of receivers. -/
def cells (w : Nat) : List Cell := (List.range w).map (fun j : Nat => receiver j)

def word (w n : Nat) : List Event :=
  (List.replicate (4*n) ((cells w).map fun x => (x,Side.west))).flatten

private theorem score (n : Nat) : pairScore (List.replicate (4*n) .west) = -2*(n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [List.replicate_succ,pairScore,directionSign,↓reduceIte,ih]
    omega

private theorem slots (w : Nat) : (cells w).Nodup := by
  refine List.Pairwise.map (fun j : Nat => receiver j) ?_ List.nodup_range
  intro i j h eq
  simp [receiver] at eq
  omega

theorem consecutive (w : Nat) : Fits w (cells w) := by
  refine ⟨0,?_⟩
  intro x h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simp at hj
  simp [slot,receiver,oddColour]
  omega

private theorem reads (w n : Nat) (x : Cell) (mem : x ∈ cells w) :
    exits x (word w n) = List.replicate (4*n) .west := by
  have one (S : List Cell) (nd : S.Nodup) :
      exits x (S.map fun y => (y,Side.west)) = if x ∈ S then [.west] else [] := by
    induction S with
    | nil => simp [exits]
    | cons y ys ih =>
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
      have tail := ih unique
      by_cases h : y = x
      · subst y; simp [exits,fresh] at tail ⊢; exact tail
      · simp [exits,h,Ne.symm h] at tail ⊢; exact tail
  have single := one (cells w) (slots w)
  rw [ite_eq_left mem] at single
  have add (a b : List Event) : exits x (a++b) = exits x a ++ exits x b := by simp [exits]
  unfold word
  induction 4*n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.flatten_cons,add,single,ih,List.replicate_succ]; rfl

/-- Even a fixed group of w receivers can accumulate 2nw units while
satisfying the local supply rule. This is a score of the projected word,
not a claim about a blank-orbit trace. -/
theorem unbounded_local_width (w n : Nat) :
    2*n*w ≤ completionWidth blank (cells w) (.horizontal,0) (word w n) := by
  let k : LineKey := (.horizontal,0)
  have all (x : Cell) (h : x ∈ cells w) : siteLine x = k ∧ blank x = 0 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [siteLine,oddColour,k,receiver,blank]
  have filter : ((cells w).filter fun x => siteLine x == k) = cells w :=
    List.filter_eq_self.mpr fun x h => by simp [(all x h).1]
  have endValue : completedLine blank (cells w) k (word w n) = -2*(n : Int)*w := by
    unfold completedLine
    rw [filter]
    have each (x : Cell) (h : x ∈ cells w) :
        completed (blank x) (exits x (word w n)) = -2*(n : Int) := by
      rw [(all x h).2,reads w n x h]
      exact score n
    rw [List.map_congr_left each,List.map_const',List.sum_replicate_int,Int.mul_comm]
    simp [cells]
  have startValue : completedLine blank (cells w) k [] = 0 := by
    unfold completedLine
    rw [filter]
    have each (x : Cell) (h : x ∈ cells w) : completed (blank x) (exits x []) = 0 := by
      rw [(all x h).2]; rfl
    rw [List.map_congr_left each,List.map_const',List.sum_replicate_int,Int.mul_zero]
  have box := (prefix_extrema_bounds (completedLine blank (cells w) k) [] (word w n) []).1
  rw [List.append_nil,List.nil_append,endValue] at box
  have top := (prefix_extrema_bounds (completedLine blank (cells w) k) [] [] (word w n)).2
  rw [List.nil_append,List.nil_append,startValue] at top
  change 2*n*w ≤ completionWidth blank (cells w) k (word w n)
  dsimp only [completionWidth]
  have cast : ((2*n*w : Nat) : Int) = -(-2*(n : Int)*w) := by
    simp [Int.neg_mul]
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Strip
