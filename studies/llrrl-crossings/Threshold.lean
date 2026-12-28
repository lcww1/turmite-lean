import Record

/-! A single crossing count at the outer cut pays for all the inner cuts.
An unmatched positive colour is sufficient as a unit of budget. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics

def active (T : ℕ) := (Window.sitesRead world T).card

/-- Number of distinct sites currently displaying the fourth nonzero symbol. -/
def fours (T : ℕ) := ((Window.sitesRead world T).filter
    fun z => (walk LLRRL blank T).symbols (mirror z) = 4).card

theorem fours_le (T : ℕ) : fours T ≤ active T :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem active_le (T : ℕ) : active T ≤ 4 * (R T+1)^2 := by
  have h := Finset.card_le_card (support T)
  rw [box_size] at h
  unfold active
  rwa [sq, ← mul_assoc]

theorem cap (d T : ℕ) : snapshot d T ≤ 2 * (fours T : ℤ) := by
  classical
  let four (z : Ant.P) := (walk LLRRL blank T).symbols (mirror z) = 4
  rw [snapshot_eq]
  unfold C I total
  simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ band d T, (if four z then (2:ℤ) else 0) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← value_eq]
      unfold four
      generalize (walk LLRRL blank T).symbols (mirror z) = n
      unfold value
      split <;> split <;> omega
    _ = 2 * (((band d T).filter four).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      have h : ((band d T).filter four).card ≤ fours T := by
        apply Finset.card_le_card
        exact fun _ hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩
      omega

/-- No first-record premise. The simultaneous bounds all refer to the horizon T. -/
theorem paid (T d X : ℕ) (credit : ∀ j ≤ d, snapshot j T ≤ 2*(X:ℤ)) :
    (H d T : ℝ) ≤ (49/50:ℝ)^d * T + 49 * X + 350 := by
  induction d with
  | zero =>
    have u : (H 0 T:ℝ) ≤ T := by exact_mod_cast H_le 0 T
    rw [pow_zero,one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  | succ d ih =>
    have s := credit d (by omega)
    rw [snapshot_eq] at s
    have u := local_time d T
    have b := I_le d T
    have h : 50 * H (d+1) T ≤ 49 * H d T + 49 * X + 350 := by omega
    have h' : (50:ℝ)*H (d+1) T ≤ 49 * H d T + 49 * X + 350 := by exact_mod_cast h
    rw [pow_succ]
    linarith only [h', ih (fun j hj => credit j (by omega))]

def sufficient (d T X : ℕ) := 49*X+350 < I d T ∨ 20*X+140 < C d T

theorem exposed {T d X : ℕ} (credit : ∀ j ≤ d, snapshot j T ≤ 2*(X:ℤ))
    (h : sufficient d T X) : (d:ℝ) ≤ Real.log T / Real.log (50/49) := by
  have v := credit d le_rfl
  rw [snapshot_eq] at v
  have high : 49*X+351 ≤ H d T := by
    unfold sufficient at h
    have := I_le d T
    omega
  have large : 49*(X:ℝ)+351 ≤ H d T := by exact_mod_cast high
  have a : 1 ≤ (49/50:ℝ)^d*T := by linarith [paid T d X credit]
  have b : (50/49:ℝ)^d ≤ T := by
    calc
      _ = (50/49:ℝ)^d * 1 := by ring
      _ ≤ (50/49:ℝ)^d * ((49/50:ℝ)^d*T) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow];norm_num
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 50/49)),← Real.log_pow]
  exact Real.log_le_log (by positivity) b

theorem shell_bound {T m d : ℕ} (ht : First T) (far : d+m < R T)
    (hits : 20*fours T + 140 < A (landing T) m T) :
    (d:ℝ) ≤ Real.log T / Real.log (50/49) :=
  exposed (X := fours T) (fun j _ => cap j T) (.inr (hits.trans_le (record_shell ht far)))

theorem original_cut {T d B : ℕ} (hB : active T ≤ B)
    (many : 99*B ≤ I d T ∨ 40*B ≤ C d T) :
    ∀ j ≤ d, Good j T := by
  intro j hj
  have bd := cap j T
  rw [snapshot_eq] at bd
  have n := fours_le T
  have a := I_le j T
  have mono (f : Ant.P → ℕ) : total f d T ≤ total f j T := by
    apply Finset.sum_le_sum_of_subset
    intro z h
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,hj.trans_lt lt⟩
  have c : C d T ≤ C j T := mono _
  have i : I d T ≤ I j T := mono _
  unfold Good
  omega

end TurmiteLean.Highways.PhaseOne
