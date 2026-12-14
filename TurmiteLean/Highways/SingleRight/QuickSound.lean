import TurmiteLean.Highways.SingleRight.QuickStep
import TurmiteLean.Highways.SingleRight.KernelChunks

/-! Every accepted block starting in an exact grid agrees with the
original iterated square walker. Joins propagate exactness from blank. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

variable {m n o : Nat} {z : Grid}

private def Guard (k : Cont) : Prop :=
  ∀ x u h lo hi bot above t ok, (k x u h lo hi bot above t ok).ok = true → ok = true

private theorem output_ok {k : Cont} (g : Guard k) (u a b c d dt : Nat) (h : Side) :
    (send k z u a b c d dt h).ok = true → z.ok = true := by
  cases h <;> intro h <;> simp only [send,move] at h <;>
    have v := g _ _ _ _ _ _ _ _ _ h <;> simp_all only [Bool.and_eq_true]

private theorem guard (m : Nat) (y : Int) (i : Nat) : Guard (loop m y i) := by
  induction i with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact h
  | succ i ih =>
    intro x u h lo hi bot above t ok
    let a : Grid := ⟨x,0,h,lo,hi,bot,above,t,ok⟩
    change (feed (step m (loop m y i)) a u).ok = true → a.ok = true
    rw [arrange]
    simp only [choose]
    generalize (view m a).a = p
    generalize (view m a).b = q
    generalize (view m a).c = r
    cases Nat.ble p q <;> cases Nat.ble p r <;> cases Nat.ble q r <;>
      exact output_ok ih _ _ _ _ _ _ _

private theorem go (hm : m+1 < 4096) (i u : Nat) (y : Int) (e : Exact m o z)
    (last : (view m z).d = m+1) (coord : z.y = y + i + ↑(2*u))
    (ok : (feed (loop m y i) z u).ok = true) :
    feed (loop m y i) z u = iterate m i z := by
  induction i generalizing z u with
  | zero =>
    change {z with y := y+↑(2*u)} = z
    rw [show y+↑(2*u) = z.y by omega]
  | succ i ih =>
    have eq : feed (loop m y (i+1)) z u =
        feed (loop m y i) (advance m z) (u+upwards (winner m z)) :=
      one _ _ hm e.valid last
    rw [eq] at ok ⊢
    have good : (advance m z).ok = true := guard m y i _ _ _ _ _ _ _ _ _ ok
    rw [iterate]
    refine ih _ (e.advanced hm good) (fourth e.valid hm good) ?_ ok
    change (hop (paint m (m+1) z)).y = _
    unfold winner
    cases h : (paint m (m+1) z).h <;> simp only [hop,h,upwards] <;>
      simp only [paint,place] <;> omega

theorem fast_eq (hm : m+1 < 4096) (e : Exact m o z) (n : Nat)
    (ok : (fast m n z).ok = true) : fast m n z = iterate m n z := by
  cases n with
  | zero => rfl
  | succ n =>
    let y := (advance m z).y - n
    change (feed (loop m y n) (advance m z) 0).ok = true at ok
    have good : (advance m z).ok = true := guard m y n _ _ _ _ _ _ _ _ _ ok
    exact go hm n 0 y (e.advanced hm good) (fourth e.valid hm good)
      (by unfold y; omega) ok

/-- Each untrusted checkpoint statement requires an exact starting grid.
Only a join from blank will discharge this premise. -/
def Block (m n : Nat) (a b : Grid) : Prop :=
  ∀ o, Exact m o a → iterate m n a = b ∧ Exact m o b

theorem block {m n : Nat} {a b : Grid} (hm : Nat.ble (m+1) 4095 = true)
    (eq : fast m n a = b) (ok : b.ok = true) : Block m n a b := by
  intro o e
  have h : m+1 < 4096 := Nat.lt_succ_of_le (Nat.ble_eq.mp hm)
  have it := (fast_eq h e n (eq.symm ▸ ok)).symm.trans eq
  subst b
  rw [← it] at ok ⊢
  exact ⟨rfl,e.many h n ok⟩

theorem join {m i j : Nat} {a b c : Grid} (l : Block m i a b)
    (r : Block m j b c) : Block m (i+j) a c := by
  intro o e
  obtain ⟨p,f⟩ := l o e
  obtain ⟨q,g⟩ := r o f
  exact ⟨chain p q,g⟩

theorem blank {m n off : Nat} {b : Grid} (p : Block m n (start off) b) :
    iterate m n (start off) = b :=
  (p off ⟨start_valid _ _,(initial _ _).symm⟩).1

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
