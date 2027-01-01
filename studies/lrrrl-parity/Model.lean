import Std

/- Seven-site free-excursion model. The clockwise circuits are 01230 and
   04560. Phases are little-endian base 5. A wrap counts a block of five
   visits at a site. Code 7 means an arrival at 0 from 6, code 0 from 3. -/
namespace Parity

structure Tally where
  c : Nat
  u : Nat
  v : Nat
  w : Nat
  x : Nat
  y : Nat
  z : Nat
  opp : Nat
  skips : Nat
  cost : Nat
  deriving DecidableEq, Repr

def zero : Tally := ⟨0,0,0,0,0,0,0,0,0,0⟩
def plus (a b : Tally) : Tally :=
  ⟨a.c+b.c,a.u+b.u,a.v+b.v,a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z,
   a.opp+b.opp,a.skips+b.skips,a.cost+b.cost⟩

def Tally.sides (a : Tally) := a.u+a.w+a.x+a.z
def Tally.far (a : Tally) := a.v+a.y

def wrap (a : Tally) (i : Nat) : Tally :=
  match i with
  | 0 => {a with c := a.c+1}
  | 1 => {a with u := a.u+1}
  | 2 => {a with v := a.v+1}
  | 3 => {a with w := a.w+1}
  | 4 => {a with x := a.x+1}
  | 5 => {a with y := a.y+1}
  | _ => {a with z := a.z+1}

def phase (m i : Nat) := m / 5^i % 5
def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def evenFace (m j : Nat) : Bool :=
  (bit (phase m 0 = 0) + bit (phase m j = 0) +
   bit (phase m (j+1) = 0) + bit (phase m (j+2) = 0)) % 2 == 0

def valid (m : Nat) : Bool := m < 78125 && evenFace m 1 && evenFace m 4

structure Exit where
  m : Nat
  t : Tally
  done : Bool
  deriving Repr

-- Process complete visits until reaching the exterior. Exhausting fuel is
-- explicitly a failure. The finite lemma below excludes this at every entry.
def walk : Nat → Nat → Nat → Bool → Tally → Int → Exit
  | 0, m, _, _, t, _ => ⟨m,t,false⟩
  | fuel+1, m, j, outside, t, p =>
    let i := j % 7
    let r := phase m i
    let right := r != 0 && r != 4
    let n := if r == 4 then m - 4*5^i else m + 5^i
    let a := if r == 4 then wrap t i else t
    if i == 0 then
      let next := if (j == 0) == right then 1 else 4
      let b := if right then {a with skips := a.skips+1} else a
      walk fuel n next false b (if right then p else p+2)
    else
      let far := i == 2 || i == 5
      let skip := right && outside
      let b := if skip then {a with skips := a.skips+1, opp := a.opp + (if far then 1 else 0)} else a
      let q := if far then (if right && !outside then p-2 else p)
               else (if right then p else p+1)
      if right == outside then ⟨n,{b with cost := q.toNat},decide (0 ≤ q)⟩
      else walk fuel n (if i == 3 then 0 else i+1) false b q

def group (m i : Nat) := walk 11 m i true zero 0
def entries := [1,2,3,4,5,6]

-- A path appends a complete group at an exterior entry.
inductive Path (start : Nat) : Nat → Tally → Prop where
  | nil : Path start start zero
  | snoc {m t i} : Path start m t → i ∈ entries →
      Path start (group m i).m (plus t (group m i).t)

def finish := 19531 -- 1111111 in base five
def balanced (k : Nat) (t : Tally) : Prop :=
  t.c = k ∧ t.sides = 4*k ∧ t.far = 2*k

def equalCounts (k : Nat) (t : Tally) : Prop :=
  t.c = k ∧ t.u = k ∧ t.v = k ∧ t.w = k ∧ t.x = k ∧ t.y = k ∧ t.z = k

def minimum (k : Nat) := 6*k + if k % 2 = 0 then 4 else 2

-- A residue r contributes one left turn if nonempty and r-1 right turns.
def L (m i : Nat) : Int := if phase m i == 0 then 0 else 1
def R (m i : Nat) : Int := ((phase m i - 1 : Nat) : Int)
def I (m i : Nat) := L m i + 2*R m i
def potP (m : Nat) : Int :=
  2*L m 0 + L m 1 + L m 3 + L m 4 + L m 6 - 2*(R m 2 + R m 5)
def potQ (m : Nat) : Int :=
  I m 1 + I m 3 + I m 4 + I m 6 - 2*L m 0 - I m 2 - I m 5

def account (m n : Nat) (a : Tally) : Prop :=
  (a.cost : Int) + 6*a.far + potP m =
    4*a.c + 2*(a.sides : Int) + 2*a.opp + potP n ∧
  2*(a.skips : Int) + 4*a.c + 8*a.far + potQ m =
    4*(a.opp : Int) + 8*a.sides + potQ n
instance (m n : Nat) (a : Tally) : Decidable (account m n a) := by
  unfold account
  infer_instance

def localCheck (m : Nat) : Bool :=
  !valid m || entries.all fun i =>
    let e := group m i
    e.done && valid e.m && decide (account m e.m e.t)

set_option maxRecDepth 4096
end Parity
