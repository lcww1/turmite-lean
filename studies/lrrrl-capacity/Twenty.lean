import Rows
namespace Corners
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def atN (a : List Nat) (i : Nat) := a[i]?.getD 0
def source (i : Nat) := ((data i).drop 1).take 9
def target (i : Nat) := (data i).drop 16
def adjacent (i j : Nat) := (data i).length == 25 && target i == source j
def cost (i : Nat) := atN (data i) 0

def cycleOK (ids : List Nat) : Bool :=
  let rotated := ids.drop 1 ++ ids.take 1
  (ids.length == 7 || ids.length == 14) && ids.isPerm ids.eraseDups &&
  (ids.zip rotated).all (fun x => adjacent x.1 x.2) &&
  7*864*ids.length == 5*816*ids.length + 21*(ids.map cost).sum

-- The three levels begin at offsets 1, 10 and 16. Each stores
-- [n0,n1,x0,y0,x1,y1]. Every edge is read at both endpoints.
def sites (r : Nat) := [(1,r),(10,r),(16,1-r),(10,1-r)]
def visits (id r : Nat) :=
  (sites r).map fun (j,s) => atN (data id) (j+s)
def sent (id r : Nat) :=
  let d := data id
  [atN d (1+r) - atN d (4+2*r), atN d (10+r) - atN d (13+2*r),
   atN d (19+2*(1-r)),atN d (13+2*(1-r))]
def received (id r : Nat) :=
  let d := data id
  [atN d (12+2*r), atN d (18+2*(1-r)), atN d (10+(1-r)) - atN d (12+2*(1-r)),
   atN d (1+r) - atN d (3+2*r)]

def readFace (id r a k : Nat) (both : Bool) : Profile :=
  let read := fun (xs : List Nat) (i : Nat) => atN xs ((a+i)%4)
  let n := read (visits id r)
  let e := read (sent id r)
  ⟨n 0,n 1,n 2,n 3,e 0,e 1,e 2,e 3,both,k⟩

-- Rows are rotated so the obstruction begins at the head.
def obstruction (t : Example) : Pattern :=
  let k := t.k
  let i := atN t.ids
  let r := t.start
  if t.size = 1 then .side k (readFace (i 0) 0 1 k true) (readFace (i 0) 1 1 k true)
  else if t.size = 3 then .three k (readFace (i 0) r 2 k false)
    (readFace (i 1) (1-r) 0 k true) (readFace (i 2) r 0 k false)
  else .four k (readFace (i 0) r 2 k false) (readFace (i 1) (1-r) 0 k true)
    (readFace (i 2) r 0 k true) (readFace (i 3) (1-r) 0 k false)

def valid (t : Example) : Bool :=
  cycleOK t.ids && t.start < 2 && (t.size == 1 || t.size == 3 || t.size == 4) &&
    t.ids.all (fun i => sent i 0 == received i 0 && sent i 1 == received i 1)

theorem sizes : twenty.length = 20 ∧
    (twenty.filter (fun t => t.ids.length == 7)).length = 14 ∧
    (twenty.filter (fun t => t.ids.length == 14)).length = 6 := by decide +kernel

theorem checkedTwenty : twenty.all (fun t => valid t && deficit (obstruction t)) = true :=
  by decide +kernel

theorem allTwenty (t : Example) (h : t ∈ twenty) :
    valid t = true ∧ ¬ Possible (obstruction t) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedTwenty t h)
  exact ⟨a,exclude b⟩

#print axioms sizes
#print axioms allTwenty
end Corners
