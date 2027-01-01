import Account
open WordAnt Finset
namespace AtlasBridge.Boundary
set_option autoImplicit false
variable {n : ℕ} [NeZero n]

theorem quadratic (W : Word n) (he : Even (lefts W n)) (ht : theta W ≤ 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ) :
    let d := (distInf (roomAt W s T) (roomAt W s 0) : ℝ)
    (costL W - 1) * d * (d+1) / 2 - allowance W * d ≤ T := by
  let h := roomAt W s 0
  let m := distInf (roomAt W s T) h
  have partialSum (k : ℕ) : (time W s T (far h k) : ℝ) +
      (costL W - 1) * (k * (m : ℝ) - (k : ℝ) * (k-1) / 2) - allowance W * k ≤ T := by
    induction k with
    | zero => simpa using (Nat.cast_le (α := ℝ)).mpr (time_le W s T (far h 0))
    | succ k ih =>
      have lk : (time W s T (far h (k+1)) : ℝ) + (costL W-1) * ((m : ℝ) - k) ≤
          time W s T (far h k) + allowance W := layer W he ht s zero T k
      push_cast
      linarith
  change (costL W - 1) * (m : ℝ) * (m+1) / 2 - allowance W * m ≤ T
  linarith [partialSum m, Nat.cast_nonneg (α := ℝ) (time W s T (far h m))]

theorem square (W : Word n) (he : Even (lefts W n)) (ht : theta W ≤ 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ) :
    reach W s T ^ 2 ≤ 2*T + 9 := by
  classical
  obtain ⟨t,mt,eq⟩ := exists_mem_eq_sup (range (T+1)) (nonempty_range_iff.mpr (by omega))
    (fun t => distInf (roomAt W s t) (roomAt W s 0))
  have le : t ≤ T := Nat.le_of_lt_succ (mem_range.mp mt)
  unfold reach
  rw [eq]
  have b := quadratic W he ht s zero t
  dsimp only at b
  set d := distInf (roomAt W s t) (roomAt W s 0)
  have q : (d : ℝ)^2 ≤ 2*(t : ℝ) + 9 := by
    by_cases sep : Separate W
    · simp only [costL,allowance,ite_eq_left sep] at b
      linarith [sq_nonneg (4*(d : ℝ)-17)]
    · simp only [costL,allowance,ite_eq_right sep] at b
      linarith [sq_nonneg (2*(d : ℝ)-3)]
  have v : d^2 ≤ 2*t+9 := by exact_mod_cast q
  omega

-- The iteration and coordinate comparison follow AtlasBridge.fromRoomBound.
theorem noTail (A : Word n) (s : State n)
    (bound : ∀ T, farthest .left A s T ^ 2 ≤ 2*T + 9) :
    ¬ Translates (position A s) := by
  rintro ⟨N,p,_,D,hd,tail⟩
  let P := position A s
  have iter (k : ℕ) : P (N+k*p) = P N + k • D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, show P (N+k*p+p) = P (N+k*p) + D from
        tail _ (by omega), ih, succ_nsmul, add_assoc]
  let k := 16 * (N+p+10)
  let T := N+k*p
  let σ := Side.left
  have up : N+k*p ≤ T := le_rfl
  have b₁ := near σ A s up
  have b₀ := near σ A s (show N ≤ T by omega)
  have grow (z : ℤ) (hz : z ≠ 0) : k ≤ ((k : ℤ) * z).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz)
  have h₁ := congrArg Prod.fst (iter k)
  have h₂ := congrArg Prod.snd (iter k)
  have nz : D.1 ≠ 0 ∨ D.2 ≠ 0 := by
    by_contra! h
    exact hd (Prod.ext h.1 h.2)
  have big : k ≤ 2 * (farthest σ A s T + 1) := by
    change (P (N+k*p)).1 = (P N).1 + k • D.1 at h₁
    change (P (N+k*p)).2 = (P N).2 + k • D.2 at h₂
    rw [nsmul_eq_mul] at h₁ h₂
    have gap {x y z u : ℤ} {r : ℕ} (e : y = x + u)
        (g : k ≤ u.natAbs) (a : (x-z).natAbs ≤ r) (b : (y-z).natAbs ≤ r) :
        k ≤ 2*r := by omega
    rcases nz with h | h
    · exact gap (z := (P 0).1) h₁ (grow _ h) (le_trans (le_max_left _ _) b₀) (le_trans (le_max_left _ _) b₁)
    · exact gap (z := (P 0).2) h₂ (grow _ h) (le_trans (le_max_right _ _) b₀) (le_trans (le_max_right _ _) b₁)
  have lower : 8*(N+p+9) ≤ farthest σ A s T := by unfold k at big; omega
  have bad := (Nat.pow_le_pow_left lower 2).trans (bound T)
  unfold T k at bad
  nlinarith

theorem certify (A W : Word n) (e : Side.left.word W = A)
    (he : Even (lefts W n)) (eq : thetaQ W = 1) : Excluded A := by
  subst A
  apply noTail
  intro T
  rw [farthest_left]
  exact square W he (by rw [theta_eq,eq]; norm_num) _ (fun _ => rfl) T

#print axioms AtlasBridge.Boundary.quadratic
#print axioms AtlasBridge.Boundary.square
#print axioms AtlasBridge.Boundary.certify
end AtlasBridge.Boundary
