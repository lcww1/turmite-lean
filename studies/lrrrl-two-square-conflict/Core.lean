import Std
namespace Pair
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

structure Face where
  root : Nat
  finalKey : Nat
  short : Nat

def fa : Face := ⟨start [6,7,11,11] [2,5,6,5],stop [6,7,11,11],1⟩
def fb : Face := ⟨start [6,11,11,7] [5,6,5,2],stop [6,11,11,7],3⟩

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

def count (h : List Event) (i t : Nat) :=
  (h.map fun u => if u.inside && u.i == i && u.t == t then 1 else 0).sum
def early (f : Face) (h : List Event) :=
  count h f.short 1 + count h f.short 2 + count h f.short 3
def fifth (f : Face) (h : List Event) := count h (4-f.short) 4
def sixth (f : Face) (h : List Event) := count h (4-f.short) 5
def score (f : Face) (h : List Event) :=
  early f h + 4*fifth f h + 8*sixth f h

def weight (f : Face) (u : Event) := score f [u]

theorem add (f : Face) (u : Event) (h : List Event) :
    score f (u::h) = weight f u + score f h := by
  simp only [weight,score,early,fifth,sixth,count,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil]
  omega

inductive History (f : Face) : Nat → List Event → Prop
 | done : History f f.finalKey []
 | step {s i h} : i < 4 → go s i ≠ 0 → History f (go s i) h →
     History f s (event s i :: h)

-- The mask is a set of suffix scores. Empty means there is no completion.
def key (z : Nat) := z % 2^88
def dest (z i : Nat) := (z >>> (88+18*i))%262144
def options (z : Nat) := (List.range 16).filter fun j => (z >>> (160+j)) % 2 == 1

-- Verify the effect of every accepted step on the four actual visit ranks.
def clocks (s v i : Nat) : Bool :=
  (List.range 4).all fun k =>
    (event v k).t == (event s k).t + (if i = k then 1 else 0)

def edge (f : Face) (T : Nat → Nat) (n z i : Nat) :=
  let v := go (key z) i
  let d := dest z i
  let y := T d
  let cost := weight f (event (key z) i)
  v == 0 || (decide (d < n) && key y == v && clocks (key z) v i && ((options y).all fun q => decide (cost + q ∈ options z)))

def test (f : Face) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (key z != f.finalKey || decide (0 ∈ options z)) && (List.range 4).all (edge f T n z)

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
    score f h ∈ options (T j) := by
  induction leg generalizing j with
  | done =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,he,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at z
    simpa [score,early,fifth,sixth,count] using z.1
  | @step s i h hi hv _ ih =>
    have z := ok j (Nat.zero_le _) hj
    simp only [test,Bool.and_eq_true,List.all_eq_true] at z
    have p := z.2 i (List.mem_range.mpr hi)
    simp only [edge,he,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at p
    obtain ⟨⟨⟨a,b⟩,_⟩,d⟩ := p.resolve_left hv
    have u := ih _ a b
    rw [add]
    exact of_decide_eq_true (List.all_eq_true.mp d _ u)
end Pair
