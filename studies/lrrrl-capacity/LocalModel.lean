import Std
import Prices
namespace Corners

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def phase (p i : Nat) := p / 5^i % 5
def finish := 156  -- all four phases one, least significant digit first
def entries := [0,1,2,3]

-- A run begins with an external arrival and ends at the next external departure.
-- a,b report the multiples of five at corners 0,2. Zero means no such visit,
-- one an external arrival, two an internal arrival.
structure Run where
  p : Nat
  done : Bool := false
  a : Nat := 0
  b : Nat := 0
  g : Nat := 0
  e0 : Nat := 0
  e2 : Nat := 0
  e1 : Nat := 0
  e3 : Nat := 0
  w1 : Nat := 0
  w3 : Nat := 0
  deriving Repr

def walk : Nat → Nat → Bool → Run → Run
  | 0, _, _, s => s
  | f+1, i, inside, s =>
    let r := phase s.p i
    let left := r == 0 || r == 4
    let p := if r == 4 then s.p - 4*5^i else s.p + 5^i
    let event := if inside then 2 else 1
    let v := { s with p := p
                      a := if i == 0 && r == 4 then event else s.a
                      b := if i == 2 && r == 4 then event else s.b
                      w1 := s.w1 + bit (i = 1 ∧ r = 4)
                      w3 := s.w3 + bit (i = 3 ∧ r = 4) }
    if left == inside then { v with done := true }
    else walk f ((i+1)%4) true
      { v with g := 1, e0 := v.e0 + bit (i=0), e2 := v.e2 + bit (i=2),
               e1 := v.e1 + bit (i=1), e3 := v.e3 + bit (i=3) }

def run (p i : Nat) := walk 5 i false { p := p }
def Run.x (s : Run) := s.g - s.e0
def Run.y (s : Run) := s.g - s.e2
def Run.hits (s : Run) := bit (s.a=2) + bit (s.b=2)

-- Upper two tag bits encode no hit, one at 0, one at 2, or at least two.
-- Low bits give the arrival status of the most recent fifth at each corner.
def lastBit (v old : Nat) := if v = 0 then old else bit (v=2)
def next (t : Nat) (s : Run) :=
  let h := bit (s.a=2) + 2 * bit (s.b=2)
  let k := if h = 0 then t/4 else if t/4 = 0 then h else 3
  4*k + lastBit s.a (t%2) + 2*lastBit s.b (t/2%2)
def recent (t : Nat) := t%2 + t/2%2
def bucket (t : Nat) := if t/4=0 then 0 else if t/4=3 then 2 else 1

structure Count where
  tag : Nat := 0
  h : Nat := 0
  x : Nat := 0
  y : Nat := 0
  -- Newest multiples of five first. One denotes an internal arrival.
  u : List Nat := []
  v : List Nat := []
  w1 : Nat := 0
  w3 : Nat := 0
  g : Nat := 0
  m1 : Nat := 0
  m3 : Nat := 0
  deriving Repr
def Count.early (c : Count) := c.h - recent c.tag
def push (z : Nat) (u : List Nat) := if z = 0 then u else bit (z=2) :: u
def add (c : Count) (s : Run) : Count :=
  ⟨next c.tag s,c.h+s.hits,c.x+s.x,c.y+s.y,push s.a c.u,push s.b c.v,
   c.w1+s.w1,c.w3+s.w3,c.g+s.g,c.m1+(s.g-s.e1),c.m3+(s.g-s.e3)⟩

inductive Path : Nat → Count → Prop where
  | nil : Path 0 {}
  | snoc {p c i} : Path p c → i ∈ entries → Path (run p i).p (add c (run p i))

def row (p t : Nat) :=
  let j := 16*p+t
  (chunk (j/400) >>> (18*(j%400))) % 262144
def val (v i : Nat) := (v >>> (6*i)) % 64

def ok (s : Run) : Bool :=
  s.done && s.p < 625 && s.e0 ≤ s.g && s.e2 ≤ s.g && s.a ≤ 2 && s.b ≤ 2

def checkEdge (p t z i : Nat) : Bool :=
  let s := run p i
  let u := next t s
  let v := row s.p u
  ok s && u < 16 && v != 0 && bucket u == min 2 (bucket t + s.hits) &&
    val v 0 + 2*s.hits ≤ val z 0 + s.x + s.y &&
    val v 1 ≤ val z 1 + 3*s.x + 4*s.y &&
    val v 2 ≤ val z 2 + 4*s.x + 3*s.y

def check (p t : Nat) :=
  let z := row p t
  z == 0 || entries.all (checkEdge p t z)
def checkPhase (p : Nat) := (List.range 16).all (check p)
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
end Corners
