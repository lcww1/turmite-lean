import Account

open WordAnt Finset AtlasBridge.Boundary
namespace RoomBound
set_option autoImplicit false

def AfterL {n : ℕ} [NeZero n] (W : Word n) (s : State n) (T : ℕ) : Prop :=
  ∃ v, T = v+1 ∧ letterAt W s v = .L

def Ticket : Prop :=
  ∀ (s : State 5) (T : ℕ), AfterL RRRLL s T → ∀ (f : Site → ℤ), f = Prod.fst ∨ f = Prod.snd →
  ∀ j : ℕ, 1 ≤ j →
  let S := outer f (roomAt RRRLL s 0) j
  rightRoom s.site s.dir ∉ S → (∀ r ∈ S, Uncharged RRRLL s r) →
  (both RRRLL s T S : ℝ) ≤ paid (31/13) RRRLL s T S + 35/13

-- The finite price calculation follows Josh Miller's RRRLL_theta.
theorem theta31 : thetaAt (31 / 13) RRRLL = 62 / 65 := by
  have p : ∀ v : ℕ, price (31 / 13) RRRLL v = 31 / 13 * lefts RRRLL v + 4 * inside RRRLL v := price_eq _ _
  have i0 : ∀ v ≤ 5, inside RRRLL v = 0 := fun v hv => Sep.inside_eq RRRLL_rule.2.2.1 v hv
  have l1 : lefts RRRLL 1 = 0 := by decide
  have l2 : lefts RRRLL 2 = 0 := by decide
  have l3 : lefts RRRLL 3 = 0 := by decide
  have l4 : lefts RRRLL 4 = 1 := by decide
  have l5 : lefts RRRLL 5 = 2 := by decide
  unfold thetaAt
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rw [p, i0 _ (by omega)]
    fin_cases i <;> simp [l1, l2, l3, l4, l5] <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun i : Fin 5 =>
      price (31 / 13) RRRLL (i + 1) / ((i : ℕ) + 1 : ℕ)) (mem_univ (4 : Fin 5)))
    simp only [show ((4 : Fin 5) : ℕ) = 4 from rfl, p, i0 5 le_rfl, l5]
    norm_num



noncomputable def volume (f : Site → ℤ) (s : State 5) (T j : ℕ) : ℕ :=
  both RRRLL s T (strip f (roomAt RRRLL s 0) j)

theorem layer (ticket : Ticket) (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ) (endL : AfterL RRRLL s T) (hj : 1 ≤ j) :
    65 * volume f s T (j+1) + 93 * (f (roomAt RRRLL s T) - f (roomAt RRRLL s 0)).natAbs ≤
      62 * volume f s T j + 93 * j + 175 := by
  classical
  let h := roomAt RRRLL s 0
  let Q := outer f h j
  have eq : volume f s T (j+1) = both RRRLL s T Q := by
    unfold volume both
    congr 1
    ext t
    simp only [mem_filter, Q, outer, Set.mem_ofPred_eq, h, col_roomAt, col_opp, and_true]
  have ho : rightRoom s.site s.dir ∉ Q := by
    change h ∉ Q
    intro k
    have bad : j+1 ≤ (f h - f h).natAbs := k.1
    simp at bad
  have unc : ∀ r ∈ Q, Uncharged RRRLL s r := by
    intro r hr
    refine ⟨hr.2, ?_⟩
    have ne : r ≠ rightRoom s.site s.dir := fun e => ho (e ▸ hr)
    rw [ite_eq_right ne]
    simp [ajarCorners,ajar_zero (zero _)]
  have sub : plus Q ⊆ strip f h j := by
    rintro r (k | ⟨q,k,a,b⟩)
    · exact Nat.le_of_succ_le k.1
    · have u : j+1 ≤ (f q - f h).natAbs := k.1
      change j ≤ (f r - f h).natAbs
      rcases axis with rfl|rfl <;> omega
  have ac := account (u := 31/13) (by norm_num) (by norm_num)
    RRRLL RRRLL_rule.2.1 s zero T Q _ (fun _ hr => hr.2) sub
  rw [theta31] at ac
  have pay := ticket s T endL f axis j hj ho unc
  have count : ((f (roomAt RRRLL s T) - f h).natAbs : ℝ) ≤ (j : ℝ) +
      ((touched RRRLL s T Q).filter fun z => Odd (lefts RRRLL (visits RRRLL s T z))).card := by
    exact_mod_cast axisBound RRRLL s zero T j f axis
  rw [eq]
  change 65 * _ + 93 * (f (roomAt RRRLL s T) - f h).natAbs ≤ 62 * both RRRLL s T (strip f h j) + 93 * j + 175
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith

def required : ℕ → ℕ
  | 0 => 0
  | i+1 => (65 * required i + 93 * (i+1) + 61 - 175) / 62

theorem lower (ticket : Ticket) (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (s : State 5) (zero : ∀ z, s.phase z = 0) (T i j : ℕ)
    (endL : AfterL RRRLL s T) (hj : 1 ≤ j) (hd : j+i ≤ (f (roomAt RRRLL s T) - f (roomAt RRRLL s 0)).natAbs) :
    required i ≤ volume f s T j := by
  induction i generalizing j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have k := ih (j+1) (by omega) (by omega)
    have l := layer ticket f axis s zero T j endL hj
    rw [required]
    omega

set_option maxRecDepth 5000 in
theorem exactValue : required 449 = 1021674565488 := by decide +kernel

set_option maxRecDepth 5000 in
theorem value : 10^12 < required 449 := by decide +kernel

theorem bound (ticket : Ticket) (s : State 5) (zero : ∀ z, s.phase z = 0)
    (T : ℕ) (hT : T ≤ 10^12) : reach RRRLL s T ≤ 449 := by
  apply Finset.sup_le
  intro t ht
  induction t with
  | zero => simp [distInf]
  | succ t ih =>
    by_cases a : letterAt RRRLL s t = .L
    · have endL : AfterL RRRLL s (t+1) := ⟨t,rfl,a⟩
      have h := mem_range.mp ht
      have each (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) :
          (f (roomAt RRRLL s (t+1)) - f (roomAt RRRLL s 0)).natAbs ≤ 449 := by
        have le : volume f s (t+1) 1 ≤ t+1 := by
          classical
          unfold volume both
          exact (card_filter_le _ _).trans (by simp)
        by_contra! bad
        have b := lower ticket f axis s zero (t+1) 449 1 endL le_rfl bad
        have := value
        omega
      exact max_le (each _ (Or.inl rfl)) (each _ (Or.inr rfl))
    · change distInf (roomAt RRRLL s (t+1)) (roomAt RRRLL s 0) ≤ 449
      rw [roomAt_succ,ite_eq_right a]
      exact ih (mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp ht)))
end RoomBound
