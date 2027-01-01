import Staircase
import Reserve
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! A sufficient test on the first reservation of each sampled shell. It
need not be made at the activation nor involve the eventual activating site.
Count adjacent cuts with a ratio of at least 3/2 among previous trips,
including one unit of slack in numerator and denominator. Two such cuts
in any positions earn at least one doubling. Intervening ratios can be 1.
The condition is open. No numerical input is assumed here. -/

def FirstSignal (s u : ℕ) := (saved s u).card = 0 ∧ Claim s u

theorem earlier_signal {s t : ℕ} (h : 0 < (saved s t).card) :
    ∃ u < t, FirstSignal s u := by
  induction t with
  | zero => simp [saved] at h
  | succ t ih =>
    by_cases z : 0 < (saved s t).card
    · obtain ⟨u,l,m⟩ := ih z
      exact ⟨u,by omega,m⟩
    refine ⟨t,Nat.lt_succ_self t,Nat.eq_zero_of_not_pos z,?_⟩
    rw [saved_step] at h
    split at h
    · assumption
    · omega

theorem signal_before {j t : ℕ} (h : Opens j t) :
    ∃ u, u+1 < t ∧ FirstSignal (j+2) u := by
  cases t with
  | zero =>
    have b := h.1
    simp [activations,leaders,thirds,band,sitesRead] at b
  | succ t =>
    obtain ⟨u,l,m⟩ := earlier_signal (h.1.trans_le (booked j t))
    exact ⟨u, by omega, m⟩

noncomputable def bigSteps (t : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | d,n+1 => bigSteps t (d+1) n +
      if 3*((reached (d+1) t).card+1) ≤ 2*((reached d t).card+1) then 1 else 0

theorem step_product (t d n : ℕ) :
    3^(bigSteps t d n) ≤ 2^(bigSteps t d n) * ((reached d t).card+1) := by
  induction n generalizing d with
  | zero => simp [bigSteps]
  | succ n ih =>
    have m := ih (d+1)
    rw [bigSteps]
    split
    next h =>
      rw [pow_succ,pow_succ]
      calc
        _ ≤ 2^(bigSteps t (d+1) n) * ((reached (d+1) t).card+1) * 3 :=
          Nat.mul_le_mul_right 3 m
        _ = 2^(bigSteps t (d+1) n) * (3*((reached (d+1) t).card+1)) := by ring
        _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left _ h
    next =>
      rw [Nat.add_zero]
      have := split_supply 1 d t
      exact m.trans (Nat.mul_le_mul_left _ (by omega))

theorem two_per_double (m n : ℕ) (h : 2*n ≤ m) :
    2^m * 2^n ≤ 3^m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,pow_mul,pow_mul]
  calc
    _ = ((2:ℕ)^2 * 2)^n * 2^r := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)

/-- At a=22 and q=3, look before the first second read of shell 25+3n.
Of the 3n adjacent comparisons from peak cutoff 23, 2n must pass. -/
def EarlyDensity (a q : ℕ) :=
  ∀ n u, FirstSignal (a+3+q*n) u → 2*n ≤ bigSteps u a (q*n)

theorem early_cost {a q : ℕ} (h : EarlyDensity a q) : Cost a q := by
  intro n t z
  obtain ⟨u,l,r⟩ := signal_before z
  rw [show a+1+q*n+2=a+3+q*n by omega] at r
  have b := (two_per_double _ _ (h n u r)).trans (step_product u a (q*n))
  have m := Nat.le_of_mul_le_mul_left b (Nat.two_pow_pos _)
  exact m.trans (Nat.succ_le_succ ((previous a u).trans (rising 0 (by omega : u ≤ t))))

theorem early_result {a q : ℕ} (hq : 0 < q) (h : EarlyDensity a q) :
    Renew ∧ ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) :=
  ⟨cost_renew (early_cost h),cost_log hq (early_cost h)⟩

#print axioms signal_before
#print axioms early_result
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
