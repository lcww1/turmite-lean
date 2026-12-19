import TurmiteLean.Highways.SweepTape
import TurmiteLean.Highways.Recurrence

/-! Finite tape runs bounded above before each step. The terminal head can
reach the ceiling. Absolute coordinates are measured in a selected atlas
frontier direction. No rotation of the rule word or its colour phase is used. -/
namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

/-- Every old visit count consulted by this certificate must be in the finite
opening. A physical target can have any positive colour modulus. -/
def Agrees (opening target : Word) : Prop :=
  ∀ j, j<opening.turns.length →
    target.turns[j%target.turns.length]?.getD .left = opening.turns[j]?.getD .left

/-- The initial segment of the infinite repetition of a literal word. -/
def prefixOf (w : Word) (last : Nat) : Word :=
  ⟨(List.range (last+1)).map (fun j => w.turns[j%w.turns.length]?.getD .left),by simp⟩

theorem agrees_original (w : Word) (last : Nat) : Agrees (prefixOf w last) w := by
  intro j hj
  simp only [prefixOf,List.length_map,List.length_range] at hj
  simp [prefixOf,hj]

def extendWord (opening : Word) (suffix : List Rotor) : Word :=
  ⟨opening.turns++suffix,by simp [opening.nonempty]⟩

theorem agrees_suffix (opening : Word) (suffix : List Rotor) : Agrees opening (extendWord opening suffix) := by
  intro j hj
  have lo : j<opening.turns.length+suffix.length := by omega
  simp [extendWord,List.getElem?_append,Nat.mod_eq_of_lt lo,hj]

def countAt (c : Nat) : Nat → Nat
  | 0 => c % 4096
  | n+1 => countAt (c / 4096) n

private def writeCount (c : Nat) : Nat → Nat → Nat
  | 0, v => 4096*(c/4096)+v
  | n+1, v => 4096*writeCount (c/4096) n v + c%4096

private theorem countAt_writeCount (c n v j : Nat) (hv : v < 4096) :
    countAt (writeCount c n v) j = if j = n then v else countAt c j := by
  induction n generalizing j c with
  | zero =>
    cases j with
    | zero => simp only [writeCount, countAt, ite_true]; omega
    | succ j =>
      simp only [writeCount, countAt, Nat.succ_ne_zero, ite_false]
      congr 1 <;> omega
  | succ n ih =>
    cases j with
    | zero => simp only [writeCount, countAt, Nat.zero_ne_add_one, ite_false]; omega
    | succ j =>
      simp only [writeCount, countAt, Nat.succ.injEq]
      rw [show (4096 * writeCount (c/4096) n v + c%4096)/4096 = writeCount (c/4096) n v by omega, ih]

private theorem countAt_at (c n : Nat) : countAt c n = (c/4096^n)%4096 := by
  induction n generalizing c with
  | zero => simp [countAt]
  | succ n ih => rw [countAt,ih,Nat.div_div_eq_div_mul,Nat.pow_succ']

private theorem writeCount_at (c n v : Nat) : writeCount c n v =
    c%4096^n + 4096^n*(4096*((c/4096^n)/4096)+v) := by
  induction n generalizing c with
  | zero => simp [writeCount,Nat.mod_one]
  | succ n ih =>
    rw [writeCount,ih,Nat.pow_succ',Nat.mod_mul (a:=4096) (b:=4096^n),← Nat.div_div_eq_div_mul]
    simp only [Nat.mul_add,Nat.mul_assoc]; omega

def fastAdvance (w : Word) (s : Tape) : Option Tape :=
  let scale := 4096^s.row
  let high := s.here / scale
  let old := high%4096
  if old<w.turns.length ∧ old+1<4096 then
    move {s with here:=s.here%scale+scale*(4096*(high/4096)+(old+1))}
      (Parity.turn (w.turns[old]?.getD .left) s.dir)
  else none

private theorem fast_eq (w : Word) (s : Tape) :
    fastAdvance w s =
      (let old := countAt s.here s.row
       if old<w.turns.length ∧ old+1<4096 then
         move {s with here:=writeCount s.here s.row (old+1)}
           (Parity.turn (w.turns[old]?.getD .left) s.dir)
       else none) := by simp only [fastAdvance,countAt_at,writeCount_at]

private theorem fast_extend {w a b} (ok : fastAdvance w a=some b) (l r : List Nat) :
    fastAdvance w (a.extend l r)=some (b.extend l r) := by
  rw [fast_eq] at ok ⊢
  dsimp only [Tape.extend] at *
  split at ok <;> try contradiction
  rw [ite_eq_left (by assumption)]
  exact move_extend ok l r

def replay (w : Word) (roof : Nat) : Nat → Tape → Option Tape
  | 0,s => some s
  | n+1,s => if s.row<roof then (fastAdvance w s).bind (replay w roof n) else none

theorem replay_extend {w h t a b} (ok : replay w h t a=some b) (l r : List Nat) :
    replay w h t (a.extend l r)=some (b.extend l r) := by
  induction t generalizing a with
  | zero => simpa [replay] using congrArg (Option.map (fun q => q.extend l r)) ok
  | succ t ih =>
    simp only [replay] at ok ⊢
    split at ok <;> try contradiction
    rename_i low
    rw [ite_eq_left (show (a.extend l r).row<h from low)]
    cases e : fastAdvance w a with
    | none => simp [e] at ok
    | some s => simpa [fast_extend e] using ih (a:=s) (by simpa [e] using ok)

theorem replay_add {w h t u a b c} (x : replay w h t a=some b) (y : replay w h u b=some c) :
    replay w h (t+u) a=some c := by
  induction t generalizing a with
  | zero => simp_all [replay]
  | succ t ih =>
    rw [Nat.succ_add,replay]; simp only [replay] at x
    split at x <;> try contradiction
    rw [ite_eq_left (by assumption)]
    cases e : fastAdvance w a with
    | none => simp [e] at x
    | some q => exact ih (by simpa [e] using x)

def view : Side → Cell → Cell
  | .north,(x,y) => (x,y) | .east,(x,y) => (-y,x)
  | .south,(x,y) => (-x,-y) | .west,(x,y) => (y,-x)

def inverse : Side → Side
  | .east => .west | .west => .east | h => h

def face (h d : Side) := match h with
  | .north => d | .east => Parity.turnLeft d
  | .south => d.opposite | .west => Parity.turnRight d

def viewed (h : Side) (s : State) : State :=
  ⟨view h s.cell,face h s.heading,fun c => s.symbols (view (inverse h) c)⟩

private theorem inv_view (h : Side) (z : Cell) : view (inverse h) (view h z)=z := by
  obtain ⟨x,y⟩ := z; cases h <;> simp [view,inverse]

private theorem coord_iff (h : Side) (u v : Cell) : view (inverse h) u=v ↔ u=view h v := by
  obtain ⟨x,y⟩ := u; obtain ⟨a,b⟩ := v
  cases h <;> simp [view,inverse,Prod.ext_iff] <;> omega

private theorem view_move (h : Side) (z : Cell) (d : Side) :
    view h (neighbour z d) = neighbour (view h z) (face h d) := by
  obtain ⟨x,y⟩ := z; cases h <;> cases d <;>
    simp [view,face,neighbour,Parity.turnLeft,Parity.turnRight,Side.opposite] <;> omega

private theorem face_turn (h : Side) (r : Rotor) (d : Side) :
    face h (Parity.turn r d) = Parity.turn r (face h d) := by
  cases h <;> cases r <;> cases d <;> rfl

theorem viewed_step (h : Side) (w : Word) (s : State) :
    viewed h (step w s) = step w (viewed h s) := by
  have read : (viewed h s).read = s.read := by simp [State.read,viewed,inv_view]
  simp only [step,read]
  simp only [viewed,view_move,face_turn]
  congr 1
  funext z
  by_cases eq : z=view h s.cell <;> simp [coord_iff,eq]

def atTime (w : Word) (h : Side) (t : Nat) := viewed h (orbit w t)

structure Represents (w : Word) (x₀ base : Int) (a : Tape) (s : State) : Prop where
  pos : s.cell=(x₀+a.west.length,base+a.row)
  heading : s.heading=a.dir
  board : ∀ (x : Int) (j : Nat), s.symbols (x,base+j)=countAt (lookup a.cols (x-x₀)) j % w.turns.length

private theorem advance_rep {opening w x₀ base a b s} (agree : Agrees opening w)
    (rep : Represents w x₀ base a s) (ok : fastAdvance opening a=some b) :
    Represents w x₀ base b (step w s) := by
  let old := countAt a.here a.row
  let h := Parity.turn (opening.turns[old]?.getD .left) a.dir
  have readEq : s.read=old%w.turns.length := by
    rw [State.read,rep.pos,rep.board]
    have hr := lookup_here a.west.reverse a.east a.here
    simp only [List.length_reverse] at hr
    simp [Tape.cols,old,show x₀+(a.west.length:Int)-x₀=a.west.length by omega,hr]
  rw [fast_eq] at ok
  change (if old<opening.turns.length ∧ old+1<4096 then move _ h else none)=some b at ok
  split at ok <;> try contradiction
  rename_i guard
  obtain ⟨cols,dir,pos⟩ := move_geometry ok x₀ base
  refine ⟨?_,?_,?_⟩
  · simpa [step,readEq,agree _ guard.1,rep.heading,rep.pos,h] using pos
  · simpa [step,readEq,agree _ guard.1,rep.heading,h] using dir.symm
  · intro x j
    rw [cols]
    simp only [step,readEq,rep.pos,rep.board,Tape.cols]
    rw [lookup_write a.west.reverse a.east a.here (writeCount a.here a.row (old+1))]
    simp only [List.length_reverse]
    by_cases hx : x=x₀+a.west.length
    · subst x
      have here := lookup_here a.west.reverse a.east a.here
      simp only [List.length_reverse] at here
      rw [show x₀+(a.west.length:Int)-x₀=a.west.length by omega]
      simp [countAt_writeCount,guard.2,Prod.mk.injEq,here,Int.ofNat_inj,Nat.mod_add_mod]
      split <;> rfl
    · simp [hx,show x-x₀ ≠ a.west.length by omega,Prod.mk.injEq]

theorem replay_physical {opening w roof n a b x y h t} (agree : Agrees opening w)
    (rep : Represents w x y a (atTime w h t)) (ok : replay opening roof n a=some b) :
    Represents w x y b (atTime w h (t+n)) ∧
    ∀ j<n, (atTime w h (t+j)).cell.2 < y+roof := by
  induction n generalizing t a with
  | zero => simp_all [replay]
  | succ n ih =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i lo
    cases e : fastAdvance opening a with
    | none => simp [e] at ok
    | some q =>
      have next : Represents w x y q (atTime w h (t+1)) := by
        simpa only [atTime,orbit,viewed_step] using advance_rep agree rep e
      obtain ⟨done,below⟩ := ih next (by simpa [e] using ok)
      refine ⟨by simpa only [show t+1+n=t+(n+1) by omega] using done,?_⟩
      intro j hj
      cases j with
      | zero => simp only [Nat.add_zero,rep.pos]; omega
      | succ j => simpa only [show t+1+j=t+(j+1) by omega] using below j (by omega)

def initial (h : Side) (l r depth : Nat) : Tape := { emptyTape l r depth with dir:=face h .north }

private theorem countAt_zero (j : Nat) : countAt 0 j=0 := by induction j <;> simp_all [countAt]

theorem initial_matches (w : Word) (h : Side) (l r depth : Nat) :
    Represents w (-(l:Int)) (-(depth:Int)) (initial h l r depth) (atTime w h 0) := by
  have e := empty_matches l r depth
  refine ⟨?_,rfl,?_⟩
  · cases h <;> simpa [atTime,orbit,viewed,view,blank,initial] using e.pos
  · have zeros (xs : List Nat) (z : ∀ i∈xs,i=0) (k : Int) : lookup xs k=0 := by
      induction xs generalizing k with
      | nil => rfl
      | cons x xs ih => simp [lookup,z x (by simp),ih (fun i h => z i (by simp [h]))]
    intro x j; rw [zeros _ (by simp [Tape.cols,initial,emptyTape]; grind),countAt_zero,Nat.zero_mod]; rfl

private theorem lookup_zero (xs : List Nat) (n : Nat) (i : Int) :
    lookup (xs++List.replicate n 0) i=lookup xs i := by
  induction xs generalizing i with
  | nil => induction n generalizing i with
           | zero => rfl
           | succ n ih =>
             simp only [List.nil_append,lookup] at ih
             simp [List.replicate_succ,lookup,ih]
  | cons x xs ih => simp only [List.cons_append,lookup]; split <;> simp [ih]

private theorem lookup_left (xs : List Nat) (n : Nat) (i : Int) :
    lookup (List.replicate n 0 ++ xs) (i+n) = lookup xs i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,lookup,Int.natCast_succ]
    split
    · rename_i e
      have neg : ∀ (s : List Nat) (k : Int), k<0 → lookup s k=0 := by
        intro s; induction s with
        | nil => simp [lookup]
        | cons a s ih => intro k hk; simp [lookup,show k≠0 by omega,ih _ (by omega : k-1<0)]
      exact (neg xs i (by omega)).symm
    · rw [show i+(↑n+1)-1=i+n by omega,ih]

theorem pad_matches {w x y a s} (rep : Represents w x y a s) (l r : Nat) :
    Represents w (x-l) y (a.extend (List.replicate l 0) (List.replicate r 0)) s := by
  refine ⟨?_,rep.heading,?_⟩
  · rw [rep.pos]; simp [Tape.extend]; omega
  · intro u j
    rw [rep.board]
    simp [Tape.cols,Tape.extend,List.append_assoc,
      show u-(x-↑l)=u-x+↑l by omega,lookup_left]
    simpa only [Tape.cols,List.append_assoc,List.cons_append] using (congrArg (fun c => countAt c j % w.turns.length) (lookup_zero a.cols r (u-x))).symm

def cut (a : Tape) (n : Nat) : Tape :=
  let cut := fun c => c / 4096^n
  ⟨a.west.map cut, cut a.here, a.east.map cut, a.row-n, a.dir⟩

theorem cut_matches {w : Word} {a : Tape} {s : State} {x₀ base : Int} (rep : Represents w x₀ base a s)
    (n : Nat) (height : n ≤ a.row) : Represents w x₀ (base+n) (cut a n) s := by
  have col (xs : List Nat) (i : Int) : lookup (xs.map (fun c => c/4096^n)) i = lookup xs i / 4096^n := by
    induction xs generalizing i with
    | nil => simp [lookup]
    | cons x xs ih => simp [lookup, ih]; split <;> rfl
  have dig (c j : Nat) : ∀ n, countAt c (n+j) = countAt (c/4096^n) j := by
    intro k
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, countAt, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
  refine ⟨?_, rep.heading, ?_⟩
  · rw [rep.pos]; simp [cut]; omega
  · intro x j
    rw [show base+n+(j:Int) = base+((n+j : Nat):Int) by omega, rep.board, dig]
    have cols : (cut a n).cols = a.cols.map (fun c => c/4096^n) := by
      simp [Tape.cols,cut,List.map_reverse]
    rw [cols,col]


end TurmiteLean.Highways.GrowingStrips
