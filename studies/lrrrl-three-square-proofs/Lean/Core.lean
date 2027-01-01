import Std
namespace Six
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Slots per vertex: exterior L, interior L, exterior R, interior R, visits used.
-- One nibble each. Low nibble of the whole key is 4 (free) or forced vertex.
def initCorner (n incoming outgoing : Nat) :=
  let l := 2*(n/5)+1
  let a := (l+outgoing-incoming)/2
  let b := l-a
  let r := outgoing-a
  a + 16*b + 256*(n-l-r) + 4096*r

def start (n e : List Nat) :=
  4 + 16*((List.range 4).map fun i =>
    initCorner n[i]! e[(i+3)%4]! e[i]! * 2^(20*i)).sum

def A := start [11,11,11,11] [7,6,7,6]
def B := start [11,11,6,11] [4,5,4,5]
def D := start [11,6,11,6] [4,5,4,5]
def stop (n : List Nat) :=
  4 + ((List.range 4).map fun i => n[i]! * 2^(20*(i+1))).sum

-- Each pair gives the internal and external contribution in that order.
abbrev Weights := List (Nat × Nat)
def X : Weights := [(0,0),(0,0),(0,0),(0,0),(0,0),(32,0)]
def Y : Weights := [(1,0),(2,0),(2,0),(2,0),(8,0),(16,0)]
-- An exterior arrival at the sixth visit adds one. This shifts the signed score by one.
def Z : Weights := [(0,0),(1,0),(1,0),(1,0),(2,0),(0,1)]

structure Face where
  root : Nat
  finalKey : Nat
  weights : List Weights
  factors : List Nat

def fa : Face := ⟨A,stop [11,11,11,11],[[],X,Z,Y],[1,1,64,1]⟩
def fb : Face := ⟨B,stop [11,11,6,11],[[],Y,[],X],[1,1,1,1]⟩
def fd : Face := ⟨D,stop [11,6,11,6],[Z,[],[],[]],[1,1,1,1]⟩

structure Event where
  i : Nat
  t : Nat
  inside : Bool

def event (s i : Nat) : Event :=
  ⟨i,(s >>> (20*(i+1)))%16,s%16 != 4⟩
def go (s i : Nat) : Nat :=
  let u := event s i
  let left := u.t%5 == 0 || u.t%5 == 4
  let j := (if left then 0 else 2) + (if u.inside then 1 else 0)
  let offset := 4+20*i+4*j
  if (u.inside && s%16 != i) || (s >>> offset)%16 == 0 then 0
  else s - s%16 - 2^offset + 2^(20*(i+1)) +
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

-- Table entries carry a set of possible scores. Bit k covers score k.
def key (z : Nat) := z % 2^84
def dest (z i : Nat) := (z >>> (84+16*i))%65536
def mask (z : Nat) := z >>> 148

-- Verify the effect of every accepted step on the four actual visit ranks.
def clocks (s v i : Nat) : Bool :=
  (List.range 4).all fun k =>
    (event v k).t == (event s k).t + (if i = k then 1 else 0)

def edge (f : Face) (T : Nat → Nat) (n z i : Nat) :=
  let v := go (key z) i
  let d := dest z i
  let y := T d
  let bits := mask y <<< weight f (event (key z) i)
  v == 0 || (decide (d < n) && key y == v && clocks (key z) v i && (bits &&& mask z) == bits)

def test (f : Face) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (key z != f.finalKey || (mask z).testBit 0) && (List.range 4).all (edge f T n z)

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
    (mask (T j)).testBit (score f h) = true := by
  induction leg generalizing j with
  | done =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,he,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at z
    exact z.1
  | @step s i h hi hv _ ih =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,Bool.and_eq_true,List.all_eq_true] at z
    have p := z.2 i (List.mem_range.mpr hi)
    simp only [edge,he,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at p
    obtain ⟨⟨⟨a,b⟩,_⟩,d⟩ := p.resolve_left hv
    have u := ih _ a b
    change (mask (T j)).testBit (weight f (event s i) + score f h) = true
    have k := congrArg (fun m : Nat => m.testBit (weight f (event s i) + score f h)) d
    simpa [Nat.testBit_and,Nat.testBit_shiftLeft,u] using k

theorem limit {m x n : Nat} (b : m < 2^n) (p : m.testBit x = true) : x < n := by
  apply Nat.lt_of_not_ge
  intro h
  have l : m < 2^x := Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) h)
  simp [Nat.testBit_lt_two_pow l] at p

end Six
