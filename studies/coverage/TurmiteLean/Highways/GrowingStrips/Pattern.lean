import TurmiteLean.Highways.GrowingStrips.Tape

/-! A strip word consists of single columns and blocks repeated n times.
A pass transfers one such block across the head an arbitrary number of times. -/
namespace TurmiteLean.Highways.GrowingStrips
open SweepTape

inductive Part where
  | col (v : Nat)
  | many (block : List Nat)
  deriving Repr, DecidableEq
abbrev Pattern := List Part

def reps (block : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => block ++ reps block n

private theorem reps_snoc (b : List Nat) (n : Nat) : reps b n ++ b = reps b (n+1) := by
  induction n with
  | zero => simp [reps]
  | succ n ih => simp only [reps,List.append_assoc] at ih ⊢; rw [ih]

def eval (n : Nat) : Pattern → List Nat
  | [] => []
  | .col x :: p => x :: eval n p
  | .many b :: p => reps b n ++ eval n p

@[simp] theorem eval_app (n : Nat) (p q : Pattern) : eval n (p++q)=eval n p ++ eval n q := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x <;> simp [eval,ih,List.append_assoc]

@[simp] theorem eval_cols (n : Nat) (xs : List Nat) : eval n (xs.map Part.col)=xs := by
  induction xs <;> simp_all [eval]

def next : Pattern → Pattern
  | [] => []
  | .col x :: p => .col x :: next p
  | .many b :: p => .many b :: (b.map Part.col ++ next p)

theorem eval_next (n : Nat) (p : Pattern) : eval n (next p)=eval (n+1) p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases x <;> simp only [next,eval,eval_app,eval_cols,ih]
    rw [← List.append_assoc,reps_snoc]

private theorem rotate_block (x : Nat) (b : List Nat) (n : Nat) :
    reps (x::b) n ++ [x]=x::reps (b++[x]) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reps,List.cons_append,List.append_assoc,ih,List.nil_append]

/-- Slide a fixed column left through compatible repetitions, rotating the
block at each slide. The argument and result store parts in reverse order. -/
private def insertCol (x : Nat) : Pattern → Pattern
  | .many (v::vs) :: tail =>
      if v=x then .many (vs++[v]) :: insertCol x tail else .col x :: .many (v::vs) :: tail
  | p => .col x :: p

private theorem insert_sound (n x : Nat) (p : Pattern) :
    eval n (insertCol x p).reverse = eval n p.reverse ++ [x] := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    cases z with
    | col => simp [insertCol,eval,List.append_assoc]
    | many b =>
      cases b with
      | nil => simp [insertCol,eval,List.append_assoc]
      | cons v vs =>
        by_cases h : v=x
        · subst v; simp [insertCol,eval,ih,List.append_assoc,rotate_block]
        · simp [insertCol,h,eval,List.append_assoc]

private def normalizeLoop (rev : Pattern) : Pattern → Pattern
  | [] => rev.reverse
  | .col x :: p => normalizeLoop (insertCol x rev) p
  | .many b :: p => normalizeLoop (.many b :: rev) p

def normal (p : Pattern) := normalizeLoop [] p

theorem normal_sound (n : Nat) (p : Pattern) : eval n (normal p) = eval n p := by
  have aux (q a : Pattern) : eval n (normalizeLoop a q) = eval n a.reverse ++ eval n q := by
    induction q generalizing a with
    | nil => simp [normalizeLoop,eval]
    | cons z q ih =>
      cases z <;> simp [normalizeLoop,ih,insert_sound,eval,List.append_assoc]
  simpa [normal,eval] using aux p []

def peel : Pattern → List Nat × Pattern
  | .col x :: q => let (xs,t) := peel q; (x::xs,t)
  | q => ([],q)

theorem peel_sound (n : Nat) (p : Pattern) : eval n p=(peel p).1 ++ eval n (peel p).2 := by
  induction p with
  | nil => rfl
  | cons z p ih => cases z <;> simp [peel,eval,ih]

structure Strip where
  west : Pattern
  here : Nat
  east : Pattern
  row : Nat
  dir : Side
  deriving DecidableEq, Repr

def Strip.atN (s : Strip) (n : Nat) : Tape := ⟨eval n s.west,s.here,eval n s.east,s.row,s.dir⟩
def Strip.pack (t : Tape) (l r : Pattern) : Strip :=
  ⟨t.west.map .col ++ l,t.here,t.east.map .col ++ r,t.row,t.dir⟩
@[simp] theorem pack_eval (t : Tape) (l r : Pattern) (n : Nat) :
    (Strip.pack t l r).atN n=t.extend (eval n l) (eval n r) := by simp [Strip.pack,Strip.atN,Tape.extend]

def attach (east : Bool) (p : Tape) (src dst : List Nat) :=
  if east then p.extend dst src else p.extend src dst

theorem attach_twice (east : Bool) (p : Tape) (a b l r : List Nat) :
    attach east (attach east p a b) l r = attach east p (a++l) (b++r) := by
  cases east <;> simp [attach,Tape.extend,List.append_assoc]

private theorem replay_attach {w h k p q} (ok : replay w h k p=some q) (east : Bool) (l r : List Nat) :
    replay w h k (attach east p l r)=some (attach east q l r) := by
  cases east <;> apply replay_extend ok

theorem transfer {w h k p src dst east}
    (unit : replay w h k (attach east p src [])=some (attach east p [] dst))
    (n : Nat) (l r : List Nat) :
    replay w h (n*k) (attach east p (reps src n ++ l) r) =
      some (attach east p l (reps dst n ++ r)) := by
  induction n generalizing l r with
  | zero => simp [reps,replay]
  | succ n ih =>
    have one := replay_attach unit east (reps src n++l) r
    simp only [attach_twice,List.nil_append] at one
    have both := replay_add one (ih l (dst++r))
    rw [← List.append_assoc (reps dst n),reps_snoc] at both
    simpa only [Nat.succ_mul,Nat.add_comm k,reps,List.append_assoc] using both

end TurmiteLean.Highways.GrowingStrips
