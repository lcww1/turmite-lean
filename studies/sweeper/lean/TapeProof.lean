import Tape
namespace Sweeper.Memory
open MapTree

def val : MapTree → Nat | nil => 0 | node w _ _ => w
def left : MapTree → MapTree | nil => nil | node _ l _ => l
def right : MapTree → MapTree | nil => nil | node _ _ r => r

theorem insertEq (n : Nat) (g : MapTree) (k c : Nat) :
    insert (n+1) g k c =
      if k=0 then node c (left g) (right g)
      else if k%2=0 then node (val g) (insert n (left g) (k/2) c) (right g)
      else node (val g) (left g) (insert n (right g) (k/2) c) := by
  cases g <;> rfl

theorem getEq (g : MapTree) (j : Nat) : get g j =
    if j=0 then val g else if j%2=0 then get (left g) (j/2) else get (right g) (j/2) := by
  cases g
  · simp [left,right,val,get]
  · rfl

theorem stored {n k : Nat} (g : MapTree) (c j : Nat) (hn : 0 < n) (h : k < 2^(n-1)) :
    get (insert n g k c) j = if j=k then c else get g j := by
  induction n generalizing g k j with
  | zero => omega
  | succ n ih =>
    rw [insertEq,getEq g j]
    rw [Nat.add_sub_cancel] at h
    by_cases hz : k = 0
    · by_cases j0 : j=0 <;> simp [hz,get,j0]
    have pos : 0 < n := by
      by_cases e : n = 0
      · rw [e] at h; simp at h; omega
      omega
    have sub : k/2 < 2^(n-1) := by
      have f : 2^n = 2^(n-1)*2 := by rw [← Nat.pow_succ,show (n-1).succ = n by omega]
      rw [f] at h
      omega
    have a := ih (left g) (j/2) pos sub
    have b := ih (right g) (j/2) pos sub
    by_cases he : k%2=0
    · simp only [ite_eq_right hz,ite_eq_left he,get,a]
      split <;> split <;> first | rfl | omega | split <;> first | rfl | omega | split <;> first | rfl | omega
    · simp only [ite_eq_right hz,ite_eq_right he,get,b]
      split <;> split <;> first | rfl | omega | split <;> first | rfl | omega | split <;> first | rfl | omega


theorem write_read {x y a b : Int} (h : safe x y) (r : safe a b) (g : MapTree) (c : Nat) :
    get (put g (key x y) c) (key a b) =
      if a=x ∧ b=y then c else get g (key a b) := by
  have h' : key x y < 2^(15-1) := by unfold key;unfold safe at h;omega
  have e : key a b = key x y ↔ a=x ∧ b=y := by unfold key;unfold safe at *;omega
  rw [put, stored _ _ _ (by decide) h']
  simp only [e]

def Fresh (i : Nat) := colour prepared i ≠ 0 ∧ ¬ Prior i

structure Valid (n : Nat) (s : Test) : Prop where
  X : s.x = (runP n prepared).x
  Y : s.y = (runP n prepared).y
  H : s.h = (runP n prepared).h
  plane : ∀ a b, safe a b →
    let m := get s.g (key a b)
    (if m = 0 then prepared.p a b else m-1) = (runP n prepared).p a b ∧
      (m=0 ↔ ¬ ∃ j, j<n ∧ atSite prepared j = (a,b))
  past : ∀ i, i<n → Fresh i → i<s.last
  witness : s.last=0 ∨ ∃ i, s.last=i+1 ∧ Fresh i

theorem advanceTest (n : Nat) (s : Test) (v : Valid n s) (h : safe s.x s.y) :
    Valid (n+1) (tick n s) := by
  let m := get s.g (key s.x s.y)
  have read : (if m=0 then prepared.p s.x s.y else m-1) = colour prepared n := by
    have z := (v.plane _ _ h).1
    rw [z,v.X,v.Y]
    rfl
  have old : (m=0 ↔ ¬ Prior n) := by
    rw [(v.plane _ _ h).2,v.X,v.Y]
    rfl
  have cond : (m=0 ∧ colour prepared n ≠ 0) ↔ Fresh n := by
    rw [old,and_comm]
    rfl
  have last : (tick n s).last = if m=0 ∧ colour prepared n ≠ 0 then n+1 else s.last := by
    simp only [tick,read,m] at *
  constructor
  · rw [runP_add]
    simp only [tick,show (if get s.g (key s.x s.y)=0 then prepared.p s.x s.y else get s.g (key s.x s.y)-1) = colour prepared n from read]
    rw [v.X,v.H];rfl
  · rw [runP_add]
    simp only [tick,show (if get s.g (key s.x s.y)=0 then prepared.p s.x s.y else get s.g (key s.x s.y)-1) = colour prepared n from read]
    rw [v.Y,v.H];rfl
  · rw [runP_add]
    simp only [tick,show (if get s.g (key s.x s.y)=0 then prepared.p s.x s.y else get s.g (key s.x s.y)-1) = colour prepared n from read]
    rw [v.H];rfl
  · intro a b ok
    have hit : (∃ j, j<n+1 ∧ atSite prepared j = (a,b)) ↔
        (a=s.x ∧ b=s.y) ∨ (∃ j, j<n ∧ atSite prepared j = (a,b)) := by
      rw [v.X,v.Y]
      constructor
      · rintro ⟨j,l,eq⟩
        by_cases k : j=n
        · subst j
          exact Or.inl (Prod.mk.inj eq.symm)
        · exact Or.inr ⟨_,by omega,eq⟩
      · rintro (⟨rfl,rfl⟩|⟨j,k,eq⟩)
        · exact ⟨n,by omega,rfl⟩
        · exact ⟨j,by omega,eq⟩
    have rr := read
    unfold m at rr
    rw [runP_add n 1]
    simp only [tick,rr,write_read h ok,hit,runP,stepP,← v.X,← v.Y]
    by_cases e : a=s.x ∧ b=s.y
    · simp only [e]
      simp [v.X,v.Y,colour]
    · simpa [e] using v.plane a b ok
  · intro i hi f
    rw [last]
    split
    · omega
    · rename_i no
      apply v.past i _ f
      have ne : i ≠ n := by intro t;subst i;exact no (cond.mpr f)
      omega
  · rw [last]
    split
    · rename_i yes
      exact .inr ⟨n,rfl,cond.mp yes⟩
    · exact v.witness

theorem valid (n : Nat) (ok : (test n).ok=true) : Valid n (test n) := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,rfl,fun a b h => ⟨rfl,?_⟩,fun i hi => by omega,.inl rfl⟩
    simp [test,beginTest,get]
  | succ n ih =>
    simp only [test,tick,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact advanceTest n _ (ih ok.1) ok.2
end Sweeper.Memory
