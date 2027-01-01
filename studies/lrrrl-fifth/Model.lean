import Table
import Std
namespace Fifth

-- A fresh clockwise square. The four phases are base-five digits, 0 first.
def phase (p i : Nat) : Nat := p / 5^i % 5
def bit (c : Prop) [Decidable c] : Nat := if c then 1 else 0

structure Step where
  p : Nat
  done : Bool
  wraps : Nat
  hits : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat
  skips : Nat
  centre : Nat
  side : Nat
  deriving Repr

-- A group starts externally. Move on the circuit whenever the outgoing
-- edge is internal. The verification excludes running out of fuel.
def walk : Nat → Nat → Bool → Step → Step
  | 0, _, _, s => s
  | f+1, i, outside, s =>
    let r := phase s.p i
    let right := r != 0 && r != 4
    let p := if r == 4 then s.p - 4*5^i else s.p + 5^i
    let w := bit (i = 0 ∧ r = 4)
    let t := { s with p := p, wraps := s.wraps+w, hits := s.hits + (if outside then 0 else w) }
    if right == outside then
      { t with
        done := true
        skips := bit outside
        centre := bit (outside ∧ i = 0)
        side := bit (outside ∧ (i = 1 ∨ i = 3)) }
    else
      walk f ((i+1)%4) false { t with
        e0 := t.e0 + bit (i = 0), e1 := t.e1 + bit (i = 1), e2 := t.e2 + bit (i = 2) }

def group (p i : Nat) := walk 5 i true ⟨p,false,0,0,0,0,0,0,0,0⟩
def miss (s : Step) (e : Nat) := 1-s.skips-e

structure Count where
  age : Nat
  hits : Nat
  Q : Nat
  q0 : Nat
  sides : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  deriving Repr

def zero : Count := ⟨0,0,0,0,0,0,0,0⟩
-- Age counts the multiples of five at 0 from the first internal one inclusive.
def tick (a : Nat) (s : Step) :=
  if a = 0 ∧ s.hits = 0 then 0 else a+s.wraps

def add (c : Count) (s : Step) : Count :=
  ⟨tick c.age s, c.hits+s.hits, c.Q+s.skips, c.q0+s.centre, c.sides+s.side,
   c.m0+miss s s.e0, c.m1+miss s s.e1, c.m2+miss s s.e2⟩

def entries := [0,1,2,3]
inductive Path : Nat → Count → Prop where
  | nil : Path 0 zero
  | snoc {p c i} : Path p c → i ∈ entries →
      Path (group p i).p (add c (group p i))

def finish := 156 -- 1111 in base five

def atRow (p a b : Nat) : Nat :=
  let n := 12*p+3*a+b
  (chunk (n/300) >>> (30*(n%300))) % 1073741824
def val (z j : Nat) := (z >>> (6*j)) % 64

def validStep (s : Step) : Bool :=
  s.done && s.wraps ≤ 1 && s.hits ≤ s.wraps && s.p < 625 &&
  s.skips+s.e0 ≤ 1 && s.skips+s.e1 ≤ 1 && s.skips+s.e2 ≤ 1

def move (z v : Nat) (s : Step) : Bool :=
  v != 0 &&
  val v 0 ≤ val z 0+s.skips &&
  val v 1 + 2*s.hits ≤ val z 1+s.skips &&
  val v 2 ≤ val z 2+3*miss s s.e0+4*miss s s.e2 &&
  val v 3 ≤ val z 3+2*miss s s.e0+2*s.skips+s.centre+3*s.side &&
  val v 4 ≤ val z 4+3*miss s s.e0+2*miss s s.e1+2*miss s s.e2

def checkEdge (p a b z i : Nat) : Bool :=
  let s := group p i
  validStep s && move z (atRow s.p (min 3 (tick a s)) (min 2 (b+s.hits))) s

def check (p a b : Nat) : Bool :=
  let z := atRow p a b
  z == 0 || entries.all (checkEdge p a b z)

def checkPhase (p : Nat) : Bool :=
  (List.range 4).all fun a => (List.range 3).all fun b => check p a b

def Segment (lo len : Nat) : Prop :=
  ∀ p, lo ≤ p → p < lo + len → checkPhase p = true

theorem segment {lo len : Nat}
    (h : (List.range' lo len).all checkPhase = true) : Segment lo len := by
  intro m a b
  exact List.all_eq_true.mp h m (by simp only [List.mem_range']; exact ⟨m-lo, by omega, by omega⟩)

theorem merge {lo a b : Nat} (l : Segment lo a) (r : Segment (lo+a) b) :
    Segment lo (a+b) := by
  intro m u v
  by_cases w : m < lo+a
  · exact l m u w
  · exact r m (by omega) (by omega)
end Fifth
