import TimeMap
namespace Sweeper.Memory.Affine.Census
deriving instance DecidableEq for Sweeper.Memory.Affine.Arc
set_option maxRecDepth 100000

structure Mark where
  x : Int
  z : Int
  c : Nat
  line : Line

def plus (a : Line) (k : Nat) : Line := ⟨a.s,a.c+k⟩
def less (a b : Line) : Line := ⟨a.s-b.s,a.c-b.c⟩
def add (a b : Line) : Line := ⟨a.s+b.s,a.c+b.c⟩

def attach (k : Nat) (a : Line) (e : Event) : Mark :=
    ⟨e.x-3*((k:Int)-6),e.z-((k:Int)-6),e.c,a⟩

def stamps (k : Nat) (a : Line) : List Event → List Mark
  | [] => []
  | e::es => attach k a e :: stamps k (plus a 1) es

def stepLine (q k : Nat) : Line :=
  ⟨24,24*((k:Int)-6)+clockQ ((q+k)%3) 0⟩
def rel (q : Nat) : Nat → Line
  | 0 => ⟨0,0⟩
  | k+1 => add (rel q k) (stepLine q k)
def openingTime (q k : Nat) := less (rel q k) (rel q 6)
def closingTime (q k : Nat) : Line :=
    less (openingTime q (k+1)) ⟨0,tailLen ((q+k)%3)⟩

def blocks (q k : Nat) := stamps k (openingTime q k) (opening ((q+k)%3)) ++
   stamps k (closingTime q k) (closing ((q+k)%3))
def stream (q : Nat) : Nat → List Mark
  | 0 => []
  | k+1 => stream q k ++ blocks q k

def arc (a b : Line) : Arc := ⟨plus a 1,plus b 1⟩
def keep (z : Arc) : Bool := !(below (gap z) ⟨48,1835⟩ || below z.r ⟨0,0⟩ || below ⟨24,1082⟩ z.l)
structure Bank where
  mem : MapTree
  arcs : List Arc

def push (l : List Arc) (old : Option Line) (e : Mark) :=
  match old with
  | none => l
  | some a =>
    let z := arc a e.line
    if e.c ≠ 0 ∧ keep z then z::l else l

def record (s : Bank) (e : Mark) : Bank :=
  let k := key e.x e.z
  ⟨put s.mem k (some e.line),push s.arcs (get s.mem k) e⟩

def empty : Bank := ⟨.nil,[]⟩
def recovered (q : Nat) : List Arc := ((stream q 13).foldl record empty).arcs

end Sweeper.Memory.Affine.Census
