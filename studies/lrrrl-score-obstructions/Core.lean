import Std
namespace Five
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Slots per vertex: exterior L, interior L, exterior R, interior R, visits used.
-- Four bits per quota, five for visits. Low nibble of the whole key is 4 (free) or forced vertex.
def initCorner (n incoming outgoing : Nat) :=
  let l := 2*(n/5)+1
  let a := (l+outgoing-incoming)/2
  let b := l-a
  let r := outgoing-a
  a + 16*b + 256*(n-l-r) + 4096*r

def start (n e : List Nat) :=
  4 + 16*((List.range 4).map fun i =>
    initCorner n[i]! e[(i+3)%4]! e[i]! * 2^(21*i)).sum

def stop (n : List Nat) :=
  4 + ((List.range 4).map fun i => n[i]! * 2^(20+21*i)).sum

-- Each pair gives the internal and external contribution in that order.
abbrev Weights := List (Nat × Nat)
structure Face where
  root : Nat
  finalKey : Nat
  weights : List Weights
  factors : List Nat

def w0 : Weights := [(5,0), (43,0), (43,0), (43,0), (197,0), (0,23), (0,0), (0,0), (0,0), (113,0), (0,0), (0,39), (0,39), (0,39), (0,0), (0,0)]
def w1 : Weights := [(0,0), (30,0), (30,0), (30,0), (115,0), (0,122), (0,0), (0,0), (0,0), (49,0), (0,89), (0,49), (0,49), (0,49), (0,0), (0,0)]
def w2 : Weights := [(0,0), (35,0), (35,0), (35,0), (133,0), (0,190), (0,0), (0,0), (0,0), (102,0), (0,172), (0,13), (0,13), (0,13), (0,0), (0,38)]
def w3 : Weights := [(0,0), (33,0), (33,0), (33,0), (133,0), (0,177), (0,0), (0,0), (0,0), (96,0), (0,142), (0,17), (0,17), (0,17), (0,0), (0,0)]
def w4 : Weights := [(100,0), (130,0), (130,0), (130,0), (320,0), (0,100), (0,0), (0,0), (0,0), (224,0), (0,100), (0,0), (0,0), (0,0), (0,0), (0,0)]
def w5 : Weights := [(37,0), (17,0), (17,0), (17,0), (116,0), (0,32), (0,0), (0,0), (0,0), (83,0), (0,30), (0,70), (0,70), (0,70), (0,0), (0,0)]
def w6 : Weights := [(3,0), (61,0), (61,0), (61,0), (148,0), (0,105), (0,0), (0,0), (0,0), (100,0), (0,75), (0,25), (0,25), (0,25), (0,0), (0,0)]
def fa : Face := ⟨start [11, 11, 16, 11] [9, 6, 7, 8],stop [11, 11, 16, 11],[[],[],w4,[]],[1,1,1,1]⟩
def fb : Face := ⟨start [16, 16, 16, 16] [9, 8, 7, 10],stop [16, 16, 16, 16],[w4,w0,w5,w1],[1,1,1,1]⟩
def fc : Face := ⟨start [11, 16, 16, 16] [9, 6, 7, 8],stop [11, 16, 16, 16],[[],w1,w6,w0],[1,1,1,1]⟩
def fd : Face := ⟨start [16, 16, 11, 16] [9, 8, 7, 10],stop [16, 16, 11, 16],[w6,w2,[],w3],[1,1,1,1]⟩
def fe : Face := ⟨start [16, 16, 11, 16] [9, 6, 7, 8],stop [16, 16, 11, 16],[w5,w3,[],w2],[1,1,1,1]⟩

structure Event where
  i : Nat
  t : Nat
  inside : Bool

def event (s i : Nat) : Event :=
  ⟨i,(s >>> (20+21*i))%32,s%16 != 4⟩
def go (s i : Nat) : Nat :=
  let u := event s i
  let left := u.t%5 == 0 || u.t%5 == 4
  let j := (if left then 0 else 2) + (if u.inside then 1 else 0)
  let offset := 4+21*i+4*j
  if (u.inside && s%16 != i) || (s >>> offset)%16 == 0 then 0
  else s - s%16 - 2^offset + 2^(20+21*i) +
      (if left == u.inside then 4 else (i+1)%4)

def credit (w : Weights) (t : Nat) (b : Bool) : Nat :=
  let z := w.getD t (0,0)
  if b then z.1 else z.2

def weight (f : Face) (u : Event) :=
  f.factors[u.i]! * credit f.weights[u.i]! u.t u.inside
def score (f : Face) (h : List Event) := (h.map (weight f)).sum

inductive History (f : Face) : Nat → List Event → Prop
 | done : History f f.finalKey []
 | step {s i h} : i < 4 → go s i ≠ 0 → History f (go s i) h →
     History f s (event s i :: h)

-- Zero price means no completion. Otherwise price bounds one plus every suffix score.
def key (z : Nat) := z % 2^88
def dest (z i : Nat) := (z >>> (88+18*i))%262144
def price (z : Nat) := z >>> 160

-- Verify the effect of every accepted step on the four actual visit ranks.
def clocks (s v i : Nat) : Bool :=
  (List.range 4).all fun k =>
    (event v k).t == (event s k).t + (if i = k then 1 else 0)

def edge (f : Face) (T : Nat → Nat) (n z i : Nat) :=
  let v := go (key z) i
  let d := dest z i
  let y := T d
  let cost := weight f (event (key z) i)
  v == 0 || (decide (d < n) && key y == v && clocks (key z) v i && (price y == 0 || decide (price y + cost ≤ price z)))

def test (f : Face) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (key z != f.finalKey || decide (1 ≤ price z)) && (List.range 4).all (edge f T n z)

def Part (f : Face) (T : Nat → Nat) (n a b : Nat) :=
  ∀ j, a ≤ j → j < b → test f T n j = true

theorem part {f T n a b} (p : (List.range' a (b-a)).all (test f T n) = true) :
    Part f T n a b := by
  intro j x y
  exact List.all_eq_true.mp p j (by simp only [List.mem_range']; exact ⟨j-a,by omega,by omega⟩)

theorem combine {f T n a b c} (l : Part f T n a b) (r : Part f T n b c) :
    Part f T n a c := by
  intro j x y
  by_cases h : j < b
  · exact l j x h
  · exact r j (by omega) y

theorem covered {f T n} (ok : Part f T n 0 n) {s h} (leg : History f s h)
    (j : Nat) (hj : j < n) (he : key (T j) = s) :
    1 + score f h ≤ price (T j) := by
  induction leg generalizing j with
  | done =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,he,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at z
    simpa [score] using z.1
  | @step s i h hi hv _ ih =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,Bool.and_eq_true,List.all_eq_true] at z
    have p := z.2 i (List.mem_range.mpr hi)
    simp only [edge,he,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at p
    obtain ⟨⟨⟨a,b⟩,_⟩,d⟩ := p.resolve_left hv
    have u := ih _ a b
    change 1 + (weight f (event s i) + score f h) ≤ price (T j)
    rcases d with d | d <;> omega
end Five
