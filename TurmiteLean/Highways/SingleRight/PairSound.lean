import TurmiteLean.Highways.SingleRight.Interpolate

/-! Synchronised endpoint traces determine every intermediate blank orbit.
Coordinates and headings coincide. The interpolation is on distances to
the next right, including the wrap state, and on the physical clocks. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

structure Aligned (x y : Grid) : Prop where
  col : x.x = y.x
  row : x.y = y.y
  head : x.h = y.h
  guard : x.ok = y.ok

structure Span (w : Weights) (o m n k : Nat) (x y z : Grid) : Prop where
  left : Aligned x y
  right : Aligned x z
  time : Mix w x.clock y.clock z.clock
  cells : ∀ p, Mix w (dist m o x p) (dist n o y p) (dist k o z p)

structure Range (w : Weights) (m n k : Nat) : Prop where
  mlt : m+1 < 4096
  nlt : n+1 < 4096
  klt : k+1 < 4096
  line : Mix w m n k

variable {w : Weights} {o m n k : Nat} {x y z : Grid} {s : Pair}

theorem Aligned.corner_eq (a : Aligned x y) (o : Nat) (h : Side) :
    corner x o h = corner y o h := by simp only [corner,a.col,a.row]

theorem Aligned.hopped (a : Aligned x y) : Aligned (hop x) (hop y) := by
  cases e : y.h <;> constructor <;> simp [hop,a.head,a.col,a.row,a.guard,e]

theorem Span.hopped (g : Span w o m n k x y z) : Span w o m n k (hop x) (hop y) (hop z) := by
  refine ⟨g.left.hopped,g.right.hopped,?_,?_⟩
  · simp only [hop_clock]; exact g.time.add (.const _ 1)
  · intro p; simp only [hop_dist]; exact g.cells p

theorem Span.frame (g : Span w o m n k x y z) (h : Side) :
    Quad w (order h (corners m x)) (order h (corners n y)) (order h (corners k z)) := by
  obtain ⟨a,b,c,d⟩ := ordered m o x h
  obtain ⟨e,f,i,j⟩ := ordered n o y h
  obtain ⟨p,q,r,t⟩ := ordered k o z h
  constructor <;> simp only [← a,← b,← c,← d,← e,← f,← i,← j,← p,← q,← r,← t,
    ← g.left.corner_eq,← g.right.corner_eq] <;> exact g.cells _

theorem Span.placed (g : Span w o m n k x y z) (u : Range w m n k)
    {a b c : Result} (ab : a.heading = b.heading) (ac : a.heading = c.heading)
    (tm : Mix w a.moves b.moves c.moves) (v : Quad w a.vals b.vals c.vals)
    (ha : a.vals.bound m) (hb : b.vals.bound n) (hc : c.vals.bound k) :
    Span w o m n k (place m x a) (place n y b) (place k z c) := by
  refine ⟨⟨g.left.col,g.left.row,ab,g.left.guard⟩,⟨g.right.col,g.right.row,ac,g.right.guard⟩,
    g.time.add tm,?_⟩
  intro p
  by_cases away : ∀ e, p ≠ corner x o e
  · rw [untouched u.mlt ha p away,
        untouched u.nlt hb p (fun e => by rw [← g.left.corner_eq]; exact away e),
        untouched u.klt hc p (fun e => by rw [← g.right.corner_eq]; exact away e)]
    exact g.cells p
  obtain ⟨e,eq⟩ := Classical.not_forall.mp away
  have eq' := Classical.not_not.mp eq
  subst p
  have A := ordered m o (place m x a) x.h
  have B := ordered n o (place n y b) y.h
  have C := ordered k o (place k z c) z.h
  dsimp only at A B C
  rw [KernelMachine.placed x u.mlt ha] at A
  rw [KernelMachine.placed y u.nlt hb] at B
  rw [KernelMachine.placed z u.klt hc] at C
  have step (h : Side) (a' b' c' : Nat)
      (f : dist m o (place m x a) (corner x o h) = a')
      (l : dist n o (place n y b) (corner y o h) = b')
      (r : dist k o (place k z c) (corner z o h) = c') (p : Mix w a' b' c') :
      Mix w (dist m o (place m x a) (corner x o h))
        (dist n o (place n y b) (corner x o h)) (dist k o (place k z c) (corner x o h)) := by
    rw [f,g.left.corner_eq,l,← g.left.corner_eq,g.right.corner_eq,r]
    exact p
  rw [← g.left.head] at B
  rw [← g.right.head] at C
  have ha' := step _ _ _ _ A.1 B.1 C.1 v.a
  have hb' := step _ _ _ _ A.2.1 B.2.1 C.2.1 v.b
  have hc' := step _ _ _ _ A.2.2.1 B.2.2.1 C.2.2.1 v.c
  have hd' := step _ _ _ _ A.2.2.2 B.2.2.2 C.2.2.2 v.d
  cases h : x.h <;> rw [h] at ha' hb' hc' hd' <;> cases e <;>
    first | exact ha' | exact hb' | exact hc' | exact hd'

theorem Span.swept (g : Span w o m n k x y z) (u : Range w m n k)
    (a : Valid m o x) (b : Valid n o y) (c : Valid k o z) (go : Bool)
    (same : (paint m (reset m go) x).h = (paint n (reset n go) y).h) :
    Span w o m n k (paint m (reset m go) x) (paint n (reset n go) y)
      (paint k (reset k go) z) := by
  have q : Quad w (view m x) (view n y) (view k z) := by
    unfold view; rw [← g.left.head,← g.right.head]; exact g.frame _
  have rs : Mix w (reset m go) (reset n go) (reset k go) := by
    cases go
    · exact .const _ 0
    · exact u.line.add (.const _ 1)
  have a' := sweep_bound (h := x.h) (view_bound a) go
  have b' := sweep_bound (h := y.h) (view_bound b) go
  have c' := sweep_bound (h := z.h) (view_bound c) go
  change (sweep (reset m go) x.h (view m x)).heading =
    (sweep (reset n go) y.h (view n y)).heading at same
  rw [← g.left.head] at same b'
  rw [← g.right.head] at c'
  obtain ⟨head,tm,quad⟩ := interpolate q rs same
  have r := g.placed u same head tm quad a' b' c'
  conv at r =>
    arg 7; rw [g.left.head]
  conv at r =>
    arg 8; rw [g.right.head]
  exact r

def Good (s : Pair) : Prop := s.agree = true ∧ s.lo.ok = true ∧ s.hi.ok = true

theorem before {m n : Nat} (u : Good (next m n s)) : Good s :=
  ⟨(Bool.and_eq_true_iff.mp u.1).1,
    hop_ok (z := paint m (m+1) s.lo) u.2.1,hop_ok (z := paint n (n+1) s.hi) u.2.2⟩

theorem earlier {i : Nat} (u : Good (many m n i s)) : Good s := by
  induction i generalizing s with
  | zero => exact u
  | succ i ih => exact before (m := m) (n := n) (ih (s := next m n s) u)

def Linked (w : Weights) (o m n k : Nat) (s : Pair) : Prop :=
  Exact m o s.lo ∧ Exact n o s.hi ∧ ∃ z, Exact k o z ∧ Span w o m n k s.lo s.hi z

theorem linked_origin (o : Nat) (u : Range w m n k) : Linked w o m n k (origin o) := by
  have init (a : Nat) : Exact a o (start o) := ⟨start_valid _ _,(initial _ _).symm⟩
  have al : Aligned (start o) (start o) := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨init _,init _,start o,init _,⟨al,al,.const _ 0,?_⟩⟩
  have read0 (a i : Nat) : read a 0 i = a := by
    change ((0 >>> (12*i)) % 4096) ^^^ a = a
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod,Nat.zero_xor]
  have rows (j : Int) : row (start o) j = 0 := by simp [row,start,stack]
  intro p
  change Mix w (dist m o (start o) p) (dist n o (start o) p) (dist k o (start o) p)
  simp only [dist,rows,read0,ite_self]
  exact u.line

private theorem hop_inj (e : (hop x).h = (hop y).h) : x.h = y.h := by
  cases a : x.h <;> cases b : y.h <;> simp [hop,a,b] at e ⊢

theorem Linked.advanced (l : Linked w o m n k s) (u : Range w m n k)
    (ok : Good (next m n s)) : Linked w o m n k (next m n s) := by
  obtain ⟨a,b,z,c,g⟩ := l
  have same : (advance m s.lo).h = (advance n s.hi).h :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok.1).2
  have p : Span w o m n k (advance m s.lo) (advance n s.hi) (advance k z) :=
    (g.swept u a.valid b.valid c.valid true (hop_inj same)).hopped
  exact ⟨a.advanced u.mlt ok.2.1,b.advanced u.nlt ok.2.2,_,c.advanced u.klt
    (p.right.guard.symm.trans ok.2.1),p⟩

theorem Linked.iterated (l : Linked w o m n k s) (u : Range w m n k)
    (i : Nat) (ok : Good (many m n i s)) : Linked w o m n k (many m n i s) := by
  induction i generalizing s with
  | zero => exact l
  | succ i ih =>
    rw [many] at ok ⊢
    exact ih (l.advanced u (earlier ok)) ok

theorem replay {i : Nat} (u : Range w m n k) (cert : many m n i (origin o) = s)
    (ok : Good (stop m n s)) : Linked w o m n k (stop m n s) := by
  have h : Good s := ⟨(Bool.and_eq_true_iff.mp ok.1).1,ok.2⟩
  have l : Linked w o m n k s := by
    subst s
    exact (linked_origin o u).iterated u _ h
  obtain ⟨a,b,z,c,g⟩ := l
  have same : (finish m s.lo).h = (finish n s.hi).h :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok.1).2
  exact ⟨a.finished u.mlt,b.finished u.nlt,_,c.finished u.klt,
    g.swept u a.valid b.valid c.valid false same⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval
