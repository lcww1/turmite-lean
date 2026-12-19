import TurmiteLean.Highways.WordWalker

/-! An exact horizontal tape of columns above a movable floor. Four bits encode
one physical symbol. A successful run stays inside its horizontal window and
above its floor. Its left and right ends can therefore be extended arbitrarily. -/

namespace TurmiteLean.Highways.SweepTape

structure Tape where
  west : List Nat   -- nearest first
  here : Nat
  east : List Nat   -- nearest first
  row : Nat
  dir : Side
  deriving DecidableEq, Repr

def digit (c : Nat) : Nat → Nat
  | 0 => c % 16
  | n+1 => digit (c / 16) n

private def put (c : Nat) : Nat → Nat → Nat
  | 0, v => 16*(c/16)+v
  | n+1, v => 16*put (c/16) n v + c%16

private theorem digit_put (c n v j : Nat) (hv : v < 16) :
    digit (put c n v) j = if j = n then v else digit c j := by
  induction n generalizing j c with
  | zero =>
    cases j with
    | zero => simp only [put, digit, ite_true]; omega
    | succ j =>
      simp only [put, digit, Nat.succ_ne_zero, ite_false]
      congr 1 <;> omega
  | succ n ih =>
    cases j with
    | zero => simp only [put, digit, Nat.zero_ne_add_one, ite_false]; omega
    | succ j =>
      simp only [put, digit, Nat.succ.injEq]
      rw [show (16 * put (c/16) n v + c%16)/16 = put (c/16) n v by omega, ih]

def Tape.extend (a : Tape) (l r : List Nat) : Tape :=
  { a with west := a.west ++ l, east := a.east ++ r }

def move (a : Tape) (h : Side) : Option Tape :=
  match h with
  | .north => some {a with row := a.row+1, dir := h}
  | .south => match a.row with
    | 0 => none
    | n+1 => some {a with row := n, dir := h}
  | .west => match a.west with
    | [] => none
    | z::l => some ⟨l,z,a.here::a.east,a.row,h⟩
  | .east => match a.east with
    | [] => none
    | z::r => some ⟨a.here::a.west,z,r,a.row,h⟩

def advance (w : Word) (a : Tape) : Option Tape :=
  let old := digit a.here a.row
  let v := (old+1)%w.turns.length
  if v < 16 then move {a with here := put a.here a.row v} (Parity.turn (w.turns[old]?.getD .left) a.dir)
  else none

def run (w : Word) : Nat → Tape → Option Tape
  | 0, a => some a
  | n+1, a => (advance w a).bind (run w n)

theorem move_extend {a b : Tape} {h : Side} (ok : move a h = some b) (l r : List Nat) :
    move (a.extend l r) h = some (b.extend l r) := by
  cases a with | mk west here east row dir =>
    cases h <;> cases west <;> cases east <;> cases row <;>
      simp [move] at ok <;> subst b <;> rfl

private theorem advance_extend {w : Word} {a b : Tape} (ok : advance w a = some b) (l r : List Nat) :
    advance w (a.extend l r) = some (b.extend l r) := by
  unfold advance at *
  dsimp only [Tape.extend] at *
  split at ok
  · rw [ite_eq_left (by assumption)]
    exact move_extend ok l r
  · contradiction

theorem run_extend {w : Word} {a b : Tape} {n : Nat} (ok : run w n a = some b) (l r : List Nat) :
    run w n (a.extend l r) = some (b.extend l r) := by
  induction n generalizing a with
  | zero => simpa [run] using congrArg (Option.map (fun s => s.extend l r)) ok
  | succ n ih =>
    simp only [run] at *
    cases h : advance w a with
    | none => simp [h] at ok
    | some c => simpa [advance_extend h l r] using ih (a := c) (by simpa [h] using ok)

theorem run_add {w : Word} {a b c : Tape} {m n : Nat}
    (ab : run w m a = some b) (bc : run w n b = some c) : run w (m+n) a = some c := by
  induction m generalizing a with
  | zero => simp_all [run]
  | succ m ih =>
    rw [Nat.succ_add, run]
    cases h : advance w a with
    | none => simp [run,h] at ab
    | some z => simpa [h] using ih (a := z) (by simpa [run,h] using ab)

def lookup : List Nat → Int → Nat
  | [], _ => 0
  | z::zs, i => if i = 0 then z else lookup zs (i-1)

theorem lookup_here (l r : List Nat) (c : Nat) :
    lookup (l ++ c::r) l.length = c := by
  induction l with
  | nil => simp [lookup]
  | cons a l ih => simpa [lookup, show (l.length:Int)+1 ≠ 0 by omega] using ih

theorem lookup_write (l r : List Nat) (c v : Nat) (i : Int) :
    lookup (l ++ v::r) i = if i = l.length then v else lookup (l ++ c::r) i := by
  induction l generalizing i with
  | nil => simp [lookup]; split <;> simp_all
  | cons a l ih =>
    simp only [List.cons_append, lookup, List.length_cons, Int.natCast_succ]
    by_cases hi : i = 0
    · simp [hi, show (0:Int) ≠ l.length+1 by omega]
    · rw [ite_eq_right hi, ite_eq_right hi, ih]
      split <;> split <;> simp_all <;> omega

def Tape.cols (a : Tape) := a.west.reverse ++ a.here :: a.east

/-- Exact on the entire physical half-plane at or above base, including zeroes
outside the finite list. The discarded lower half-plane is unrestricted. -/
structure Matches (x₀ base : Int) (a : Tape) (s : State) : Prop where
  pos : s.cell = (x₀ + a.west.length, base + a.row)
  heading : s.heading = a.dir
  board : ∀ (x : Int) (j : Nat), s.symbols (x,base+j) = digit (lookup a.cols (x-x₀)) j

theorem move_geometry {a b : Tape} {h : Side} (ok : move a h = some b) (x₀ base : Int) :
    b.cols = a.cols ∧ b.dir = h ∧
    neighbour (x₀ + a.west.length, base + a.row) h = (x₀+b.west.length,base+b.row) := by
  cases a with | mk west here east row dir =>
    cases h <;> cases west <;> cases east <;> cases row <;>
      simp [move] at ok <;> subst b <;> simp [Tape.cols,neighbour,List.append_assoc] <;> omega

theorem advance_matches {w : Word} {a b : Tape} {s : State} {x₀ base : Int}
    (rep : Matches x₀ base a s) (ok : advance w a = some b) :
    Matches x₀ base b (step w s) := by
  let old := digit a.here a.row
  let v := (old+1)%w.turns.length
  let h := Parity.turn (w.turns[old]?.getD .left) a.dir
  have readEq : s.read = old := by
    rw [State.read, rep.pos, rep.board]
    have here := lookup_here a.west.reverse a.east a.here
    simp only [List.length_reverse] at here
    simp [Tape.cols, old, show x₀ + (a.west.length:Int) - x₀ = a.west.length by omega, here]
  change (if v < 16 then move _ h else none) = some b at ok
  have hv : v < 16 := by
    by_cases small : v < 16
    · exact small
    · simp [small] at ok
  have moved : move {a with here := put a.here a.row v} h = some b := by
    simpa [hv] using ok
  obtain ⟨cols, dir, pos⟩ := move_geometry moved x₀ base
  refine ⟨?_, ?_, ?_⟩
  · simpa [step, readEq, rep.heading, rep.pos, h] using pos
  · simpa [step, readEq, rep.heading, h] using dir.symm
  · intro x j
    rw [cols]
    simp only [step,readEq,rep.pos,rep.board,Tape.cols]
    rw [lookup_write a.west.reverse a.east a.here (put a.here a.row v)]
    simp only [List.length_reverse]
    by_cases hx : x = x₀ + a.west.length
    · subst x
      have here := lookup_here a.west.reverse a.east a.here
      simp only [List.length_reverse] at here
      rw [show x₀ + (a.west.length:Int) - x₀ = a.west.length by omega]
      simp [digit_put, hv, Prod.mk.injEq, here, Int.ofNat_inj] <;> rfl
    · simp [hx, show x-x₀ ≠ a.west.length by omega, Prod.mk.injEq]

theorem run_matches {w : Word} {a b : Tape} {t n : Nat} {x₀ base : Int}
    (rep : Matches x₀ base a (orbit w t)) (ok : run w n a = some b) :
    Matches x₀ base b (orbit w (t+n)) := by
  induction n generalizing a t with
  | zero => simp_all [run]
  | succ n ih =>
    cases h : advance w a with
    | none => simp [run,h] at ok
    | some z =>
      have next : Matches x₀ base z (orbit w (t+1)) := advance_matches rep h
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih next (by simpa [run,h] using ok)

/-- Every time within a successful segment remains above the represented floor. -/
theorem floor_during {w : Word} {a b : Tape} {t n : Nat} {x₀ base : Int}
    (rep : Matches x₀ base a (orbit w t)) (ok : run w n a = some b)
    (j : Nat) (hj : j ≤ n) : base ≤ (orbit w (t+j)).cell.2 := by
  induction n generalizing t a j with
  | zero =>
    have eq : j = 0 := by omega
    rw [eq,Nat.add_zero,rep.pos]; dsimp; omega
  | succ n ih =>
    cases j with
    | zero => rw [Nat.add_zero,rep.pos]; dsimp; omega
    | succ j =>
      cases h : advance w a with
      | none => simp [run,h] at ok
      | some c =>
        have next : Matches x₀ base c (orbit w (t+1)) := advance_matches rep h
        have inside := ih next (by simpa [run,h] using ok) j (by omega)
        simpa only [show t+1+j = t+(j+1) by omega] using inside

def Tape.raiseTwo (a : Tape) : Tape :=
  ⟨a.west.map (· / 256), a.here / 256, a.east.map (· / 256) ++ [0,0], a.row-2, a.dir⟩

private theorem lookup_map_pad (xs : List Nat) (i : Int) :
    lookup (xs.map (· / 256) ++ [0,0]) i = lookup xs i / 256 := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons x xs ih => simp [lookup, ih]; split <;> rfl

theorem raise_matches {a : Tape} {s : State} {x₀ base : Int} (rep : Matches x₀ base a s)
    (height : 2 ≤ a.row) : Matches x₀ (base+2) a.raiseTwo s := by
  refine ⟨?_, rep.heading, ?_⟩
  · rw [rep.pos]; simp [Tape.raiseTwo]; omega
  · intro x j
    rw [show base+2+(j:Int) = base+((j+2 : Nat):Int) by omega, rep.board]
    have cols : a.raiseTwo.cols = a.cols.map (· / 256) ++ [0,0] := by
      simp [Tape.cols,Tape.raiseTwo,List.map_reverse,List.append_assoc]
    rw [cols, lookup_map_pad]
    simp only [digit]
    congr 1
    omega

/-- Forget a finite number of low rows after a closed transient. -/
def Tape.trim (a : Tape) (n : Nat) : Tape :=
  let cut := fun c => c / 16^n
  ⟨a.west.map cut, cut a.here, a.east.map cut, a.row-n, a.dir⟩

theorem trim_matches {a : Tape} {s : State} {x₀ base : Int} (rep : Matches x₀ base a s)
    (n : Nat) (height : n ≤ a.row) : Matches x₀ (base+n) (a.trim n) s := by
  have col (xs : List Nat) (i : Int) : lookup (xs.map (fun c => c/16^n)) i = lookup xs i / 16^n := by
    induction xs generalizing i with
    | nil => simp [lookup]
    | cons x xs ih => simp [lookup, ih]; split <;> rfl
  have dig (c j : Nat) : ∀ n, digit c (n+j) = digit (c/16^n) j := by
    intro k
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, digit, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
  refine ⟨?_, rep.heading, ?_⟩
  · rw [rep.pos]; simp [Tape.trim]; omega
  · intro x j
    rw [show base+n+(j:Int) = base+((n+j : Nat):Int) by omega, rep.board, dig]
    have cols : (a.trim n).cols = a.cols.map (fun c => c/16^n) := by
      simp [Tape.cols,Tape.trim,List.map_reverse]
    rw [cols,col]

private theorem digit_zero (n : Nat) : digit 0 n = 0 := by induction n <;> simp_all [digit]

def emptyTape (left right row : Nat) : Tape := ⟨List.replicate left 0, 0, List.replicate right 0,row,.north⟩

theorem empty_matches (l r row : Nat) : Matches (-(l:Int)) (-(row:Int)) (emptyTape l r row) blank := by
  have zeros (xs : List Nat) (hz : ∀ z ∈ xs, z=0) (i : Int) : lookup xs i = 0 := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      have hx := hz x (List.mem_cons_self ..)
      have hs := ih (fun z h => hz z (List.mem_cons_of_mem _ h)) (i-1)
      simp [lookup, hx, hs]
  refine ⟨by simp [blank,emptyTape]; omega, rfl, ?_⟩
  intro x j
  rw [zeros _ (by simp [emptyTape,Tape.cols]; grind), digit_zero]
  rfl

end TurmiteLean.Highways.SweepTape
