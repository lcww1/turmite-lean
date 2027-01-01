import PayAsRead
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! Test at one instant per sampled shell. No linear shell capacity,
no assumption on an assignment of owners, and no bound on trip length.
Indices d count cutoffs from zero. Reached d means peak at least d+1.
The first sampled shell is a+3. -/
def Opens (j t : ℕ) := 0 < (activations 1 j t).card ∧
  ∀ u < t, (activations 1 j u).card = 0

def Stair (a q : ℕ) :=
  ∀ n t, Opens (a+1+q*n) t → ∀ i < n,
    2*((reached (a+q*(i+1)) t).card+1) ≤ (reached (a+q*i) t).card+1

def Cost (a q : ℕ) :=
  ∀ n t, Opens (a+1+q*n) t → 2^n ≤ entries 0 t + 1

theorem stair_cost {a q : ℕ} (h : Stair a q) : Cost a q := by
  intro n t v
  have b (i m : ℕ) (e : i+m=n) : 2^m ≤ (reached (a+q*i) t).card+1 := by
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      have l := ih (i+1) (by omega)
      have z := h n t v i (by omega)
      rw [pow_succ]
      omega
  have x := b 0 n (by omega)
  exact x.trans (Nat.succ_le_succ (previous _ t))

theorem incurred {a q : ℕ} (h : Cost a q) (n t : ℕ)
    (big : a+4+q*n < R t) : 2^n ≤ entries 0 t + 1 := by
  have hit := owner_on (d:=a+1+q*n) (t:=t) (by omega)
  have ex : ∃ u, 0 < (activations 1 (a+1+q*n) u).card := ⟨t,hit⟩
  have z : Opens (a+1+q*n) (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun i l => Nat.eq_zero_of_not_pos (Nat.find_min ex l)⟩
  exact (h n _ z).trans (Nat.succ_le_succ (rising 0 (Nat.find_min' ex hit)))

theorem cost_renew {a q : ℕ} (h : Cost a q) : Renew := by
  intro s
  let n := entries 0 s + 1
  obtain ⟨t,b⟩ := (unbounded_R.eventually (eventually_gt_atTop (a+4+q*n))).exists
  have v : entries 0 s < entries 0 t := by
    have x : entries 0 s + 1 < entries 0 t + 1 := Nat.lt_two_pow_self.trans_le (incurred h n t b)
    omega
  obtain ⟨u,l,_,e,_⟩ := last_in v
  exact ⟨u,l,e⟩

theorem number_le_time (t : ℕ) : entries 0 t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [outward_step];split <;> omega

theorem cost_log {a q : ℕ} (hq : 0 < q) (h : Cost a q) :
    ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) := by
  apply order
  apply dense_of_broad
  apply broad_of_upper
  refine IsBigO.of_bound ((a:ℝ)+5+q+(q:ℝ)*(1 + 1/Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with t ht hl
  let n := (R t - (a+5)) / q
  have b : 2^n ≤ 2*t := by
    by_cases k : 0 < n
    · have x : q*n ≤ R t - (a+5) := Nat.mul_div_le _ _
      have y : 0 < q*n := Nat.mul_pos hq k
      have := incurred h n t (by omega)
      have := number_le_time t
      omega
    rw [Nat.eq_zero_of_not_pos k,pow_zero]
    omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l : (n:ℝ) ≤ 1 + Real.log t / Real.log 2 := by
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    have x : (2:ℝ)^n ≤ 2*t := by exact_mod_cast b
    have y := Real.log_le_log (by positivity) x
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at y
    rw [← sub_le_iff_le_add',le_div_iff₀ h2]
    linarith
  have r : R t ≤ a+5+q+q*n := by
    have v : R t - (a+5) < q*(n+1) := Nat.lt_mul_div_succ _ hq
    rw [Nat.mul_add,Nat.mul_one] at v;omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by linarith)]
  calc
    _ ≤ (a:ℝ)+5+q+q*n := by exact_mod_cast r
    _ ≤ ((a:ℝ)+5+q)*Real.log t + q*((1+1/Real.log 2)*Real.log t) := by
      apply add_le_add (le_mul_of_one_le_right (by positivity) hl)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      exact l.trans (add_le_add_left hl _)
    _ = _ := by ring

theorem stair_result {a q : ℕ} (hq : 0 < q) (h : Stair a q) :
    Renew ∧ ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) :=
  ⟨cost_renew (stair_cost h),cost_log hq (stair_cost h)⟩

#print axioms stair_result
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
