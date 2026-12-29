import BandWitness
/-! Exact evaluator for short blank-walk certificates. Two sparse lists keep
repeated queries independent of the full path length. No machine arithmetic. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
open Ant Window Finset
open scoped Classical

abbrev Map (α : Type) := List (ℤ × α)
def get {α : Type} (k : ℤ) (base : α) : Map α → α
| [] => base
| (i,v)::xs => if k=i then v else get k base xs

def put {α : Type} (k : ℤ) (v : α) : Map α → Map α
| [] => [(k,v)]
| (i,w)::xs => if i=k then (k,v)::xs else (i,w)::put k v xs

theorem updated {α : Type} (k j : ℤ) (b v : α) (s : Map α) :
    get j b (put k v s) = if j=k then v else get j b s := by
  induction s with
  | nil => simp [put,get]
  | cons p s ih =>
    rcases p with ⟨i,w⟩
    by_cases h : i=k
    · subst i;by_cases e : j=k <;> simp [put,get,e]
    · simp only [put,ite_eq_right h,get,ih]
      split_ifs <;> grind

abbrev Field := Map (Map ℕ)
def atSite (b : Field) (p : P) := get p.2 1 (get p.1 [] b)
def store (b : Field) (p : P) (v : ℕ) := put p.1 (put p.2 v (get p.1 [] b)) b
theorem update_eq (b : Field) (p z : P) :
    atSite (store b p (atSite b p+1)) z = atSite b z + if z=p then 1 else 0 := by
  rcases p with ⟨x,y⟩;rcases z with ⟨u,v⟩
  simp only [atSite,store,updated,Prod.mk.injEq]
  by_cases e : u=x
  · subst u;simp only [ite_true,true_and,updated]
    split_ifs <;> simp_all
  · simp [e]

structure State where
  pos : P
  dir : Dir
  b : Field
  c0 : ℕ
  c3 : ℕ
  c4 : ℕ

def project (s : State) : World := ⟨s.pos,s.dir,atSite s.b⟩
def inc (s : State) (d : ℕ) := if shell s.pos = d+1 ∧ 3 ≤ phase (project s) then 1 else 0
def advance (s : State) : State :=
  ⟨go s.pos (out (project s)),out (project s),store s.b s.pos (atSite s.b s.pos+1),
    s.c0+inc s 0,s.c3+inc s 3,s.c4+inc s 4⟩
def run : ℕ → State
| 0 => ⟨(0,0),.N,[],0,0,0⟩
| t+1 => advance (run t)

theorem literal (t : ℕ) : w t = project (run t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Ant.step (w t) = _
    rw [ih,run]
    have a := funext (update_eq (run t).b (run t).pos)
    unfold Ant.step project advance
    simp only [a]
    rfl

theorem count (t : ℕ) :
    crossesRing 0 t = (run t).c0 ∧ crossesRing 3 t = (run t).c3 ∧
    crossesRing 4 t = (run t).c4 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [cross_tick,cross_tick,cross_tick,ih.1,ih.2.1,ih.2.2]
    unfold ringAt point switch
    rw [literal,run]
    exact ⟨rfl,rfl,rfl⟩

def owners (d t : ℕ) :=
  (((box (d+4)).filter fun z => d+1 < shell z ∧ 3 < atSite (run t).b z).image outer).card
theorem owners_eq (d t : ℕ) : ownersIn d t = owners d t := by
  unfold ownersIn pixel
  rw [literal]
  rfl

def starts (t : ℕ) := ((run t).c0+1)/2
def height (t : ℕ) := Ant.norm (faceOf (project (run t)))
def chosen (d t : ℕ) (v : List ℕ) :=
  ((v.toFinset.filter fun i => i ≤ t ∧ d < height i ∧ starts i < starts t).image starts).card

theorem starts_eq (t : ℕ) : entries 0 t = starts t := by
  rw [entries,(count t).1];rfl
theorem height_eq (t : ℕ) : row t = height t := by rw [row,literal];rfl
theorem chosen_eq (d t : ℕ) (v : List ℕ) : sample d t v = chosen d t v := by
  unfold sample
  rw [funext starts_eq,funext height_eq];rfl
end TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
