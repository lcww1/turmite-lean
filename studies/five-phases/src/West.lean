import Mirrors

/-!
A two-column test on a west-facing landing for the literal LRRLL walker.
Nothing outside the stated cells is assumed. Offsets start at the landing.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.West
open Memory Short

abbrev turnAt (s : State) (t : Nat) := letter LRRLL (old LRRLL s t)

def AtPose (s : State) (t : Nat) (x y : Int) (d : Side) :=
  pos LRRLL s t = (x,y) ∧ dir LRRLL s t = d

theorem move {s : State} {t : Nat} {x y : Int} {d : Side} {r : Rotor}
    (h : AtPose s t x y d) (v : turnAt s t = r) :
    pos LRRLL s (t+1) = neighbour (x,y) (Parity.turn r d) ∧
    dir LRRLL s (t+1) = Parity.turn r d := by
  rw [← v, ← h.1, ← h.2]
  exact ⟨rfl, rfl⟩

def Below (s : State) (t : Nat) (x y : Int) :=
  ∀ a b : Int, (b < y ∨ a = x ∧ b = y) → ink LRRLL s t (a,b) = s.symbols (a,b)

theorem preserve {s : State} {t : Nat} {x y : Int} {d : Side}
    (h : AtPose s t x y d) (a b : Int) (k : (a,b) ≠ (x,y)) :
    ink LRRLL s (t+1) (a,b) = ink LRRLL s t (a,b) := by
  have no : (a,b) ≠ (walk LRRLL s t).cell := fun e => k (e.trans h.1)
  simp only [ink,walk,step,ite_eq_right no]

theorem read_here {s : State} {t : Nat} {x y : Int} {d : Side}
    (h : AtPose s t x y d) :
    old LRRLL s t = ink LRRLL s t (x,y) := by
  rw [← h.1]; rfl

def Outer (s : State) (x y : Int) :=
  letter LRRLL (s.symbols (x,y)) = .left ∧
  letter LRRLL (s.symbols (x,y-1)) = .left

def Inner (s : State) (x y : Int) :=
  letter LRRLL (s.symbols (x+1,y-1)) = .right ∧
  letter LRRLL (s.symbols (x+1,y-2)) = .right

theorem edge {s : State} {t : Nat} {x y : Int}
    (h : AtPose s t x y .west) (b : Below s t x y) (e : Outer s x y) :
    turnAt s t = .left ∧ turnAt s (t+1) = .left ∧
    AtPose s (t+1) x (y-1) .south ∧ AtPose s (t+2) (x+1) (y-1) .east ∧
    old LRRLL s (t+2) = s.symbols (x+1,y-1) := by
  have a : turnAt s t = .left := by
    rw [turnAt, read_here h, b _ _ (by omega)]; exact e.1
  have p : AtPose s (t+1) x (y-1) .south := move h a
  have c : turnAt s (t+1) = .left := by
    rw [turnAt,read_here p,preserve h _ _ (by simp <;> omega), b _ _ (by omega)]
    exact e.2
  have q : AtPose s (t+2) (x+1) (y-1) .east := move p c
  refine ⟨a,c,p,q,?_⟩
  rw [read_here q, preserve p _ _ (by simp <;> omega),preserve h _ _ (by simp <;> omega),b _ _ (by omega)]

theorem block {s : State} {t : Nat} {x y : Int}
    (h : AtPose s t x y .west) (b : Below s t x y)
    (e : Outer s x y) (i : Inner s x y) :
    turnAt s t = .left ∧ turnAt s (t+1) = .left ∧
    turnAt s (t+2) = .right ∧ turnAt s (t+3) = .right ∧
    AtPose s (t+4) x (y-2) .west ∧
    Below s (t+4) x (y-2) := by
  obtain ⟨l,m,p,q,r⟩ := edge h b e
  have n : turnAt s (t+2) = .right := by rw [turnAt,r]; exact i.1
  have u : AtPose s (t+3) (x+1) (y-2) .south := by
    have v : AtPose s (t+3) (x+1) (y-1-1) .south := move q n
    rwa [show y-1-1=y-2 by omega] at v
  have o : turnAt s (t+3) = .right := by
    rw [turnAt, read_here u, preserve q _ _ (by simp <;> omega),
      preserve p _ _ (by simp <;> omega), preserve h _ _ (by simp <;> omega), b _ _ (by omega)]
    exact i.2
  have v : AtPose s (t+4) (x+1-1) (y-2) .west := move u o
  rw [show x+1-1=x by omega] at v
  refine ⟨l,m,n,o,v,?_⟩
  intro a c hc
  have no : (a,c) ≠ (x+1,y-2) := by simp;omega
  rw [preserve u _ _ no,preserve q _ _ (by simp <;> omega),preserve p _ _ (by simp <;> omega),
    preserve h _ _ (by simp <;> omega),b _ _ (by omega)]


/-- Exactly the symbols required for n full groups of four turns. -/
def Strip (s : State) (x y : Int) (n : Nat) :=
  AtPose s 0 x y .west ∧ ∀ j : Nat, j < n →
    Outer s x (y-2*j) ∧ Inner s x (y-2*j)

theorem reach {s : State} {x y : Int} {n : Nat} (h : Strip s x y n)
    (j : Nat) (le : j ≤ n) :
    AtPose s (4*j) x (y-2*j) .west ∧ Below s (4*j) x (y-2*j) := by
  induction j with
  | zero =>
    rw [show y-2*((0:Nat):Int) = y by omega]
    exact ⟨h.1,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨e,i⟩ := h.2 j le
    have g := (block a b e i).2.2.2.2
    rw [show 4*(j+1) = 4*j+4 by omega,
        show y-2*((j+1:Nat):Int) = y-2*j-2 by omega]
    exact g

/-- Literal LLRR and displacement (0,-2) at each successive block. -/
theorem strip_turns {s : State} {x y : Int} {n : Nat} (h : Strip s x y n)
    (j : Nat) (lt : j < n) :
    turnAt s (4*j) = .left ∧ turnAt s (4*j+1) = .left ∧
    turnAt s (4*j+2) = .right ∧ turnAt s (4*j+3) = .right ∧
    AtPose s (4*j+4) x (y-2*j-2) .west := by
  obtain ⟨a,b⟩ := reach h j (Nat.le_of_lt lt)
  obtain ⟨e,i⟩ := h.2 j lt
  obtain ⟨r,u,v,w,z,_⟩ := block a b e i
  exact ⟨r,u,v,w,z⟩

/-- The first departure from LLRR is at 4n+2 if the next inner cell turns left.
No later reads, or uniformity of the rest of the board, are assumed. -/
theorem strip_stop {s : State} {x y : Int} {n : Nat} (h : Strip s x y n)
    (tail : Outer s x (y-2*n))
    (stop : letter LRRLL (s.symbols (x+1,y-2*n-1)) = .left) :
    turnAt s (4*n) = .left ∧ turnAt s (4*n+1) = .left ∧
    AtPose s (4*n+2) (x+1) (y-2*n-1) .east ∧
    turnAt s (4*n+2) = .left ∧
    AtPose s (4*n+3) (x+1) (y-2*n) .north := by
  obtain ⟨a,b⟩ := reach h n (Nat.le_refl n)
  obtain ⟨l,m,_,p,r⟩ := edge a b tail
  have v : turnAt s (4*n+2) = .left := by rw [turnAt,r];exact stop
  have z : AtPose s (4*n+3) (x+1) (y-2*n-1+1) .north := move p v
  rw [show y-2*n-1+1 = y-2*n by omega] at z
  exact ⟨l,m,p,v,z⟩


theorem paint_one {s : State} {t : Nat} {x y : Int} {d : Side}
    (p : AtPose s t x y d) (h : ink LRRLL s t (x,y) = 0) :
    ink LRRLL s (t+1) (x,y) = 1 := by
  have a := (read_here p).trans h
  change (if (x,y) = pos LRRLL s t then (old LRRLL s t + 1) % 5 else _) = 1
  rw [p.1,ite_eq_left rfl,a]

/-- A pair of left turns lengthens the painted part of the outer column by two. -/
theorem paint_pair {s : State} {t m : Nat} {x y : Int}
    (p : AtPose s t x (y-m) .west) (b : Below s t x (y-m))
    (q : AtPose s (t+1) x (y-m-1) .south)
    (z : ∀ v : Int, s.symbols (x,v) = 0)
    (a : ∀ v : Int, y-m < v → v ≤ y → ink LRRLL s t (x,v) = 1) :
    ∀ v : Int, y-m-2 < v → v ≤ y → ink LRRLL s (t+2) (x,v) = 1 := by
  intro v lo hi
  by_cases u : v = y-m-1
  · subst v
    apply paint_one q
    rw [preserve p _ _ (by simp <;> omega),b _ _ (by omega),z]
  rw [preserve q _ _ (by simp <;> omega)]
  by_cases g : v = y-m
  · subst v
    apply paint_one p
    rw [b _ _ (by omega), z]
  rw [preserve p _ _ (by simp <;> omega)]
  exact a _ (by omega) hi

theorem paint_blocks {s : State} {x y : Int} {n : Nat}
    (h : Strip s x y n) (z : ∀ v : Int, s.symbols (x,v) = 0)
    (j : Nat) (le : j ≤ n) :
    ∀ v : Int, y-2*j < v → v ≤ y → ink LRRLL s (4*j) (x,v) = 1 := by
  induction j with
  | zero => intro v h1 h2; omega
  | succ j ih =>
    obtain ⟨p,b⟩ := reach h j (by omega)
    obtain ⟨e,i⟩ := h.2 j le
    obtain ⟨_,_,q,u,_⟩ := edge p b e
    have a := (strip_turns h j le).2.2.1
    have w : AtPose s (4*j+3) (x+1) (y-2*j-1-1) .south := move u a
    have k := paint_pair (s:=s) (t:=4*j) (x:=x) (m:=2*j) (y:=y)
      (by simpa using p) (by simpa using b) (by simpa using q) z
      (by simpa using ih (by omega))
    intro v lo hi
    rw [show 4*(j+1)=4*j+4 by omega, preserve w _ _ (by simp <;> omega),
      preserve u _ _ (by simp <;> omega)]
    exact k v (by omega) hi

/-- Immediately after the tail LL, the new strip has 2n+2 ones followed by a
zero. It is the inner column required at (x-1,y+1) for n+1 full groups.
This theorem makes no assumption about how or when that landing occurs. -/
theorem prepares {s : State} {x y : Int} {n : Nat}
    (h : Strip s x y n) (z : ∀ v : Int, s.symbols (x,v) = 0) :
    (∀ v : Int, y-2*n-2 < v → v ≤ y → ink LRRLL s (4*n+2) (x,v) = 1) ∧
    ink LRRLL s (4*n+2) (x,y-2*n-2) = 0 := by
  obtain ⟨p,b⟩ := reach h n (Nat.le_refl n)
  have e : Outer s x (y-2*n) := by unfold Outer; rw [z,z]; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,q,_,_⟩ := edge p b e
  constructor
  · have k := paint_pair (s:=s) (t:=4*n) (x:=x) (m:=2*n) (y:=y)
      (by simpa using p) (by simpa using b) (by simpa using q) z
      (by simpa using paint_blocks h z n (Nat.le_refl n))
    simpa using k
  · rw [preserve q _ _ (by simp <;> omega),preserve p _ _ (by simp <;> omega),
      b _ _ (by omega),z]

end TurmiteLean.Highways.West
