import TurmiteLean.Highways.SingleRight.PairSound

/-!
# Common right-turn prefixes form intervals of lengths

We compare the incoming headings after *every* completed right turn,
including the initial pose. Given the previous heading, this is equivalent
to comparing the index of the winning corner. The compared runs start on
a blank tape and must remain inside the checked column margin.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

variable {o m n k t : Nat}

def trajectory (m o t : Nat) := iterate m t (start o)

def Common (o t m n : Nat) : Prop :=
  ∀ i, i ≤ t →
    (trajectory m o i).ok = true ∧ (trajectory n o i).ok = true ∧
    (trajectory m o i).h = (trajectory n o i).h

theorem Common.shorten {i : Nat} (h : Common o t m n) (le : i ≤ t) :
    Common o i m n := fun j p => h j (Nat.le_trans p le)

theorem Common.symm (h : Common o t m n) : Common o t n m := by
  intro i le
  obtain ⟨a,b,e⟩ := h i le
  exact ⟨b,a,e.symm⟩

theorem Common.trans (h : Common o t m k) (g : Common o t k n) : Common o t m n := by
  intro i le
  obtain ⟨a,_,e⟩ := h i le
  obtain ⟨_,b,f⟩ := g i le
  exact ⟨a,b,e.trans f⟩

private theorem succ (m o i : Nat) :
    trajectory m o (i+1) = advance m (trajectory m o i) := by
  suffices e : ∀ z, iterate m (i+1) z = advance m (iterate m i z) from e _
  induction i with
  | zero => intro z; rfl
  | succ i ih => intro z; exact ih (advance m z)

private theorem init (m o : Nat) : Exact m o (trajectory m o 0) :=
  ⟨start_valid _ _,(initial _ _).symm⟩

private theorem hop_heading {x y : Grid} (p : (hop x).h = (hop y).h) : x.h = y.h := by
  cases a : x.h <;> cases b : y.h <;> simp [hop,a,b] at p ⊢

/-- The interpolated state is the actual grid reached after this many rights,
including at a stopping point strictly before either entrance. -/
theorem Common.span {w : Weights} (h : Common o t m n) (u : Range w m n k) :
    Span w o m n k (trajectory m o t) (trajectory n o t) (trajectory k o t) := by
  induction t with
  | zero =>
    have al : Aligned (start o) (start o) := ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨al,al,.const _ 0,?_⟩
    have read0 (a i : Nat) : read a 0 i = a := by
      change ((0 >>> (12*i)) % 4096) ^^^ a = a
      rw [Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod,Nat.zero_xor]
    have rows (j : Int) : row (start o) j = 0 := by simp [row,start,stack]
    intro p
    change Mix w (dist m o (start o) p) (dist n o (start o) p) (dist k o (start o) p)
    simp only [dist,rows,read0,ite_self]
    exact u.line
  | succ i ih =>
    have earlier := h.shorten (show i ≤ i+1 by omega)
    have g := ih earlier
    obtain ⟨a,b,_⟩ := earlier i (Nat.le_refl _)
    have c := g.right.guard.symm.trans a
    have step := (h (i+1) (Nat.le_refl _)).2.2
    rw [succ,succ] at step
    rw [succ,succ,succ]
    exact (g.swept u ((init m o).many u.mlt i a).valid
      ((init n o).many u.nlt i b).valid ((init k o).many u.klt i c).valid true
      (hop_heading step)).hopped

theorem weights (lt : m < n) (limit : n+1 < 4096) (l : m ≤ k) (r : k ≤ n) :
    ∃ w, Range w m n k := by
  refine ⟨⟨n-k,k-m,by omega⟩,by omega,limit,by omega,?_⟩
  simp only [Mix,show n-k+(k-m)=n-m by omega,Nat.sub_mul]
  have p := Nat.mul_le_mul_right n l
  have q := Nat.mul_le_mul_right m r
  have z := Nat.mul_le_mul_right k (Nat.le_of_lt lt)
  simp only [Nat.mul_comm n k, Nat.mul_comm m k, Nat.mul_comm n m] at p q z ⊢
  omega

theorem Common.between (h : Common o t m n) (limit : n+1 < 4096)
    (l : m ≤ k) (r : k ≤ n) : Common o t m k := by
  by_cases e : m = n
  · have : k = n := by omega
    rwa [this]
  obtain ⟨w,u⟩ := weights (by omega : m < n) limit l r
  intro i le
  have g := (h.shorten le).span u
  have a := (h i le).1
  exact ⟨a,g.right.guard.symm.trans a,g.right.head⟩

/-- Once two lengths diverge, no pair enclosing both can still have
a common prefix of that depth. The headings may agree again later. -/
theorem split_persists {a b : Nat} (different : ¬ Common o t a b)
    (limit : n+1 < 4096) (ma : m ≤ a) (ab : a ≤ b) (bn : b ≤ n) :
    ¬ Common o t m n := by
  intro h
  exact different ((h.between limit ma (by omega)).symm.trans (h.between limit (by omega) bn))


def terminal (m o i : Nat) := finish m (trajectory m o i)

theorem Common.final_clock {w : Weights} (h : Common o t m n)
    (u : Range w m n k) (e : (terminal m o t).h = (terminal n o t).h) :
    Mix w (terminal m o t).clock (terminal n o t).clock (terminal k o t).clock := by
  have g := h.span u
  obtain ⟨a,b,_⟩ := h _ (Nat.le_refl _)
  have c := g.right.guard.symm.trans a
  exact (g.swept u ((init m o).many u.mlt t a).valid
    ((init n o).many u.nlt t b).valid ((init k o).many u.klt t c).valid false e).time

theorem projections (m n t : Nat) (s : Pair) :
    (many m n t s).lo = iterate m t s.lo ∧ (many m n t s).hi = iterate n t s.hi := by
  induction t generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => exact ih (next m n s)

theorem common_of_good (ok : Good (many m n t (origin o))) : Common o t m n := by
  induction t with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have last : many m n (t+1) (origin o) = next m n (many m n t (origin o)) :=
      chain (i := t) (j := 1) (b := many m n t (origin o)) rfl rfl
    rw [last] at ok
    intro i hi
    by_cases p : i ≤ t
    · exact ih (before ok) i p
    have : i = t+1 := by omega
    subst i
    rw [succ,succ]
    obtain ⟨a,b⟩ := projections m n t (origin o)
    change _ = trajectory m o t at a
    change _ = trajectory n o t at b
    rw [← a,← b]
    exact ⟨ok.2.1,ok.2.2,of_decide_eq_true (Bool.and_eq_true_iff.mp ok.1).2⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval
