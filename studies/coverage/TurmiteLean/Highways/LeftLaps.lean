import TurmiteLean.Highways.WideningFamily

/-! Accelerating four left turns on a unit square. All physical colours are
natural numbers. The only bound on a colour is the length of the literal word. -/
namespace TurmiteLean.Highways.WideningFamily
open Parity

def selected (a c : Nat) : Rotor :=
  if c = a ∨ c = a+1 ∨ c = a+3 then .right else .left

theorem rule_length (a : Nat) : (rule a).turns.length = a+6 := by simp [rule]

theorem read_selected (a c : Nat) (hc : c < a+6) :
    (rule a).turns[c]?.getD .left = selected a c := by
  by_cases low : c < a
  · simp [rule,List.getElem?_append,low,selected,
      show c ≠ a by omega,show c ≠ a+1 by omega,show c ≠ a+3 by omega]
  · have e : c=a ∨ c=a+1 ∨ c=a+2 ∨ c=a+3 ∨ c=a+4 ∨ c=a+5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [rule,selected] <;> omega

def fromState (w : Word) : Nat → State → State
  | 0,s => s
  | n+1,s => fromState w n (step w s)

theorem fromState_add (w : Word) (m n : Nat) (s : State) :
    fromState w (m+n) s = fromState w n (fromState w m s) := by
  induction m generalizing s with
  | zero => simp [fromState]
  | succ m ih => rw [Nat.succ_add,fromState,fromState,ih]

theorem fromState_orbit (w : Word) (n t : Nat) :
    fromState w n (orbit w t) = orbit w (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change fromState w n (orbit w (t+1)) = _
    rw [ih,show t+1+n=t+(n+1) by omega]

structure Pose where
  cell : Cell
  dir : Side
  deriving DecidableEq, Repr

def Pose.move (p : Pose) (r : Rotor) : Pose :=
  let d := turn r p.dir
  ⟨neighbour p.cell d,d⟩

def Pose.square (p : Pose) : List Cell :=
  let p1 := p.move .left
  let p2 := p1.move .left
  [p.cell,p1.cell,p2.cell,(p2.move .left).cell]

theorem square_geom (p : Pose) :
    (((p.move .left).move .left).move .left).move .left = p ∧ p.square.Nodup := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  cases h <;> simp [Pose.square,Pose.move,turn,turnLeft,neighbour,Prod.mk.injEq] <;> omega

private def write (f : Cell → Nat) (p : Cell) (v : Nat) : Cell → Nat :=
  fun z => if z = p then v else f z

private theorem left_one (a : Nat) (p : Pose) (f : Cell → Nat) (small : f p.cell < a) :
    step (rule a) ⟨p.cell,p.dir,f⟩ =
      ⟨(p.move .left).cell,(p.move .left).dir,write f p.cell (f p.cell+1)⟩ := by
  have valid : f p.cell < a+6 := by omega
  simp [step,State.read,read_selected _ _ valid,selected,Pose.move,rule_length,
    show f p.cell ≠ a by omega,show f p.cell ≠ a+1 by omega,show f p.cell ≠ a+3 by omega,
    Nat.mod_eq_of_lt (show f p.cell+1 < a+6 by omega)]
  rfl

def addSquare (p : Pose) (f : Cell → Nat) (k : Nat) : Cell → Nat :=
  fun z => if z ∈ p.square then f z + k else f z

private theorem four (a : Nat) (p : Pose) (f : Cell → Nat)
    (clear : ∀ z ∈ p.square, f z < a) :
    fromState (rule a) 4 ⟨p.cell,p.dir,f⟩ = ⟨p.cell,p.dir,addSquare p f 1⟩ := by
  let q := p.move .left
  let r := q.move .left
  let s := r.move .left
  have dist := (square_geom p).2
  have closed : s.move .left = p := (square_geom p).1
  change [p.cell,q.cell,r.cell,s.cell].Nodup at dist
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at dist
  have ep : f p.cell < a := clear _ (by simp [Pose.square])
  have eq : write f p.cell (f p.cell+1) q.cell < a := by
    rw [write,ite_eq_right (Ne.symm dist.1.1)]
    exact clear _ (by simp [Pose.square,q])
  let f1 := write f p.cell (f p.cell+1)
  let f2 := write f1 q.cell (f1 q.cell+1)
  let f3 := write f2 r.cell (f2 r.cell+1)
  have er : f2 r.cell < a := by
    have h := clear r.cell (by simp [Pose.square,r,q])
    simpa [f2,f1,write,Ne.symm dist.1.2.1,Ne.symm dist.2.1.1] using h
  have es : f3 s.cell < a := by
    have h := clear s.cell (by simp [Pose.square,s,r,q])
    simpa [f3,f2,f1,write,Ne.symm dist.1.2.2,Ne.symm dist.2.1.2,Ne.symm dist.2.2] using h
  change step _ (step _ (step _ (step _ _))) = _
  rw [left_one a p f ep, left_one a q f1 eq, left_one a r f2 er,left_one a s f3 es,closed]
  congr 1; funext z
  change write f3 s.cell (f3 s.cell+1) z = if z ∈ [p.cell,q.cell,r.cell,s.cell] then f z+1 else f z
  simp [f3,f2,f1,write] <;> grind

private theorem first_four (a : Nat) (p : Pose) (f : Cell → Nat)
    (clear : ∀ z ∈ p.square, f z < a) (t : Nat) (ht : t<4) :
    (fromState (rule a) t ⟨p.cell,p.dir,f⟩).cell ∈ p.square := by
  let q := p.move .left
  let r := q.move .left
  let s := r.move .left
  have dist := (square_geom p).2
  change [p.cell,q.cell,r.cell,s.cell].Nodup at dist
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at dist
  have ep : f p.cell < a := clear _ (by simp [Pose.square])
  have eq : write f p.cell (f p.cell+1) q.cell < a := by
    rw [write,ite_eq_right (Ne.symm dist.1.1)]
    exact clear _ (by simp [Pose.square,q])
  let f1 := write f p.cell (f p.cell+1)
  let f2 := write f1 q.cell (f1 q.cell+1)
  have er : f2 r.cell < a := by
    have h := clear r.cell (by simp [Pose.square,r,q])
    simpa [f2,f1,write,Ne.symm dist.1.2.1,Ne.symm dist.2.1.1] using h
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · simp [fromState,Pose.square]
  · change (step _ _).cell ∈ _
    rw [left_one a p f ep]; simp [Pose.square]
  · change (step _ (step _ _)).cell ∈ _
    rw [left_one a p f ep,left_one a q f1 eq]; simp [Pose.square,q]
  · change (step _ (step _ (step _ _))).cell ∈ _
    rw [left_one a p f ep,left_one a q f1 eq,left_one a r f2 er]; simp [Pose.square,r,q]

/-- A single checked square motif represents any number of consecutive laps. -/
theorem left_laps (a : Nat) (p : Pose) (f : Cell → Nat) (k : Nat)
    (clear : ∀ z ∈ p.square, f z + k ≤ a) :
    fromState (rule a) (4*k) ⟨p.cell,p.dir,f⟩ = ⟨p.cell,p.dir,addSquare p f k⟩ := by
  induction k with
  | zero => simp [fromState]; funext z; simp [addSquare]
  | succ k ih =>
    have prev := ih (fun z hz => by have := clear z hz; omega)
    rw [Nat.mul_succ,fromState_add,prev,four]
    · congr 1; funext z; by_cases hz : z ∈ p.square <;> simp [addSquare,hz,Nat.add_assoc]
    · intro z hz
      have h := clear z hz
      simp [addSquare,hz]; omega

theorem left_laps_during (a : Nat) (p : Pose) (f : Cell → Nat) (k t : Nat)
    (clear : ∀ z ∈ p.square, f z+k ≤ a) (ht : t < 4*k) :
    (fromState (rule a) t ⟨p.cell,p.dir,f⟩).cell ∈ p.square := by
  let q := t/4
  let r := t%4
  have parts : t=4*q+r := by dsimp [q,r]; omega
  rw [parts,fromState_add,left_laps]
  · apply first_four
    · intro z hz
      have bound := clear z hz
      simp [addSquare,hz]; dsimp [q]; omega
    · dsimp [r]; omega
  · intro z hz
    have bound := clear z hz; dsimp [q]; omega

end TurmiteLean.Highways.WideningFamily
