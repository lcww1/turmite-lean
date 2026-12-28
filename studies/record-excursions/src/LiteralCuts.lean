module
public import Excursions

/-! The excursion count and excess stated entirely on the literal blank walk. -/
@[expose] public section
namespace LiteralCuts
open Atlas
local instance : Ant.Clock := Local.clock 1

def radius (t : Nat) := Atlas.record "LLRRL" t
def distance (t : Nat) :=
  let u := Atlas.run "LLRRL" t
  Atlas.norm (Atlas.ne u.p u.d)

/-- The site record as of the most recent cut, including a cut at the present time. -/
def saved (r : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if distance (t+1) ≤ r then radius (t+1) else saved r t

def completed (r : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => completed r t + if saved r t < saved r (t+1) then 1 else 0

/-- Count successful intervals, including a possible open last one. -/
def count (r T : Nat) :=
  completed r T + if saved r T < radius T then 1 else 0

def completedExtra (r a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => completedExtra r a t + (saved r (t+1) - saved r t - a)

/-- Record levels after the first a on each interval. -/
def extra (r a T : Nat) :=
  completedExtra r a T + (radius T - saved r T - a)

theorem dist_eq (t : Nat) : distance t = Ant.dist t := by
  unfold distance
  rw [Transfer.trajectory Layer.literal]
  simp only [Transfer.image, Ant.dist, Ant.face]
  cases (Ant.run t).d <;>
    simp [Transfer.heading, Transfer.reflect, Atlas.ne, Ant.nw, Atlas.norm, Ant.norm] <;> omega

theorem saved_eq (r t : Nat) : saved r t = Excursions.bank r t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [saved, Excursions.bank, dist_eq, radius, Layer.literalMax, ih]

theorem count_eq (r T : Nat) : count r T = Excursions.blocks r T := by
  have h : completed r T = Excursions.gains r T := by
    induction T with
    | zero => rfl
    | succ t ih => rw [completed, Excursions.gains, ih, saved_eq, saved_eq]
  rw [count, Excursions.blocks, h, saved_eq, radius, Layer.literalMax]

theorem extra_eq (r a T : Nat) : extra r a T = Excursions.excess r a T := by
  have h : completedExtra r a T = Excursions.closedLoss r a T := by
    induction T with
    | zero => rfl
    | succ t ih => rw [completedExtra, Excursions.closedLoss, ih, saved_eq, saved_eq]
  rw [extra, Excursions.excess, h, saved_eq, radius, Layer.literalMax]

theorem disk (r T : Nat) :
    count r T ≤ 163 * max (28 * (T.log2 + 1) + 56) r + 18587 := by
  rw [count_eq]
  exact Excursions.logarithmic r T

theorem home (T : Nat) :
    count 0 T ≤ 4564 * (T.log2 + 1) + 27715 := by
  rw [count_eq]
  exact Excursions.homeBound T

theorem levels (r a T : Nat) :
    radius T ≤ a * count r T + extra r a T := by
  rw [count_eq, extra_eq, radius, Layer.literalMax]
  exact Excursions.truncate r a T

theorem conditional (r a b T : Nat) (small : 652 * a * r ≤ radius T)
    (limited : 2 * extra r a T ≤ radius T + b) :
    radius T ≤ 2 * a * (4564 * (T.log2 + 1) + 37174) + 2 * b := by
  rw [radius, Layer.literalMax] at small
  rw [extra_eq, radius, Layer.literalMax] at limited
  exact Excursions.proportion r a b T small limited

#print axioms dist_eq
#print axioms saved_eq
#print axioms count_eq
#print axioms extra_eq
#print axioms disk
#print axioms home
#print axioms levels
#print axioms conditional
end LiteralCuts
