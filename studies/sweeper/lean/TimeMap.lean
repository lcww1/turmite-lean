import Ends
import Affine
namespace Sweeper.Memory.Affine.Census
inductive MapTree where
  | nil
  | node (v : Option Line) (l r : MapTree)
open _root_.Sweeper.Memory.Affine.Census.MapTree

def get : MapTree → Nat → Option Line
  | nil, _ => none
  | node v l r, k => if k = 0 then v else if k%2 = 0 then get l (k/2) else get r (k/2)

def insert : Nat → MapTree → Nat → Option Line → MapTree
  | 0, _, _, _ => nil
  | n+1, g, k, c =>
    let v := match g with | nil => none | node w _ _ => w
    let l := match g with | nil => nil | node _ l _ => l
    let r := match g with | nil => nil | node _ _ r => r
    if k = 0 then node c l r
    else if k%2=0 then node v (insert n l (k/2) c) r
    else node v l (insert n r (k/2) c)

def put := insert 15


def val : MapTree → Option Line | nil => none | node w _ _ => w
def left : MapTree → MapTree | nil => nil | node _ l _ => l
def right : MapTree → MapTree | nil => nil | node _ _ r => r

theorem insertEq (n : Nat) (g : MapTree) (k : Nat) (c : Option Line) :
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

theorem stored {n k : Nat} (g : MapTree) (c : Option Line) (j : Nat) (hn : 0 < n) (h : k < 2^(n-1)) :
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


theorem write_read {x y a b : Int} (h : safe x y) (r : safe a b) (g : MapTree) (c : Option Line) :
    get (put g (key x y) c) (key a b) =
      if a=x ∧ b=y then c else get g (key a b) := by
  have h' : key x y < 2^(15-1) := by unfold key;unfold safe at h;omega
  have e : key a b = key x y ↔ a=x ∧ b=y := by unfold key;unfold safe at *;omega
  rw [put, stored _ _ _ (by decide) h']
  simp only [e]


end Sweeper.Memory.Affine.Census
