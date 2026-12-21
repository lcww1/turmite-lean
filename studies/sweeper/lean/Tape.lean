import Early
namespace Sweeper.Memory

/- Replay the prepared walk with a sparse previous-visit flag and colour. -/
inductive MapTree where
  | nil
  | node (v : Nat) (l r : MapTree)
open MapTree

def get : MapTree → Nat → Nat
  | nil, _ => 0
  | node v l r, k => if k = 0 then v else if k%2 = 0 then get l (k/2) else get r (k/2)

def insert : Nat → MapTree → Nat → Nat → MapTree
  | 0, _, _, _ => nil
  | n+1, g, k, c =>
    let v := match g with | nil => 0 | node w _ _ => w
    let l := match g with | nil => nil | node _ l _ => l
    let r := match g with | nil => nil | node _ _ r => r
    if k = 0 then node c l r
    else if k%2=0 then node v (insert n l (k/2) c) r
    else node v l (insert n r (k/2) c)

def put := insert 15
def key (x y : Int) := (x+55).toNat + 128*(y+48).toNat
def safe (x y : Int) := -55 ≤ x ∧ x ≤ 72 ∧ -48 ≤ y ∧ y ≤ 79
instance (x y : Int) : Decidable (safe x y) := by unfold safe;infer_instance
structure Test where
  g : MapTree
  x : Int
  y : Int
  h : Nat
  last : Nat
  ok : Bool
def beginTest : Test := ⟨nil,0,6,3,0,true⟩
def tick (t : Nat) (s : Test) : Test :=
  let k := key s.x s.y
  let m := get s.g k
  let c := if m = 0 then prepared.p s.x s.y else m-1
  let h := (s.h+turn c)%4
  ⟨put s.g k ((c+1)%6+1),s.x+dx h,s.y+dy h,h,
    if m=0 ∧ c≠0 then t+1 else s.last, s.ok && decide (safe s.x s.y)⟩

def test : Nat → Test
  | 0 => beginTest
  | i+1 => tick i (test i)

end Sweeper.Memory
