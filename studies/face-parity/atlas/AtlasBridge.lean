import Solution
import Examples

/- Positional exclusion for the Highway Atlas, using Josh Miller's Homing Ants.
   The walker uses east/south coordinates. The observed position uses east/north.
   The literal word is read at the old phase, with no cyclic shift. -/
open WordAnt
namespace AtlasBridge
set_option autoImplicit false
variable {n : ℕ} [NeZero n]

def position (W : Word n) (s : State n) (t : ℕ) : Site :=
  ((run W s t).site.1, -(run W s t).site.2)

def Translates (P : ℕ → Site) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∃ D : Site, D ≠ (0,0) ∧ ∀ t ≥ N, P (t+p) = P t + D

def Excluded (A : Word n) : Prop :=
  ¬ Translates (position A (blank n (0,0) .N))

theorem offset (σ : Side) (x : Site) (d : Dir) :
    let r := room σ x d
    r.1 ≤ x.1 ∧ x.1 ≤ r.1 + 1 ∧ r.2 ≤ x.2 ∧ x.2 ≤ r.2 + 1 := by
  cases σ <;> cases d <;> simp [room, leftRoom, rightRoom]

theorem near (σ : Side) (A : Word n) (s : State n) {t T : ℕ} (ht : t ≤ T) :
    distInf (position A s t) (position A s 0) ≤ farthest σ A s T + 1 := by
  have h : distInf (room σ (run A s t).site (run A s t).dir) (room σ s.site s.dir)
      ≤ farthest σ A s T :=
    Finset.le_sup (f := fun i => distInf (room σ (run A s i).site (run A s i).dir)
      (room σ s.site s.dir)) (Finset.mem_range.mpr (by omega : t < T + 1))
  have h₁ := offset σ (run A s t).site (run A s t).dir
  have h₀ := offset σ s.site s.dir
  simp only [distInf, position, run] at *
  omega

theorem fromRoomBound (σ : Side) (A : Word n) (s : State n) {l C : ℝ} (hl : 0 < l)
    (bound : ∀ T : ℕ, 1 ≤ T → (farthest σ A s T : ℝ) ≤ Real.log T / l + C) :
    ¬ Translates (position A s) := by
  rintro ⟨N,p,_,D,hd,tail⟩
  let P := position A s
  have iter (k : ℕ) : P (N+k*p) = P N + k • D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, show P (N+k*p+p) = P (N+k*p) + D from
        tail _ (by omega), ih, succ_nsmul, add_assoc]
  obtain ⟨k, small⟩ := WordAnt.log_lt l C hl (N+p)
  let T := (N+p+1)*(k+1)^2
  have up : N+k*p ≤ T := by
    have h : k+1 ≤ (k+1)^2 := by nlinarith
    exact le_trans (show N+k*p ≤ (N+p+1)*(k+1) by nlinarith)
      (Nat.mul_le_mul_left _ h)
  have b := bound T (by unfold T; exact Nat.succ_le_of_lt (by positivity))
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
  have bigR : (k : ℝ) ≤ 2 * ((farthest σ A s T : ℝ) + 1) := by exact_mod_cast big
  change 2 * (Real.log (T : ℝ) / l + C + 1) < k at small
  linarith

theorem noTranslation (σ : Side) (W : Word n) (hm : Mixed W)
    (he : Even (lefts W n)) (ht : theta W < 1) (s : State n) (hs : FiniteStart s) :
    ¬ Translates (position (σ.word W) s) := by
  obtain ⟨C,hC⟩ := distance_upper σ W hm he ht s hs
  have pos : 0 < theta W := thetaAt_pos (costL_pos W) W he (lefts_pos hm)
  exact fromRoomBound σ _ s (Real.log_pos (by rw [lt_div_iff₀ pos]; linarith)) hC

theorem certify (A W : Word n) (e : Side.left.word W = A) (hm : Mixed W)
    (he : Even (lefts W n)) (q : ℚ) (eq : thetaQ W = q) (lt : q < 1) : Excluded A := by
  have ht : theta W < 1 := by rw [theta_eq,eq]; exact_mod_cast lt
  subst A
  exact noTranslation .left W hm he ht _ (finite_blank _ _)

#print axioms AtlasBridge.noTranslation
#print axioms AtlasBridge.certify
end AtlasBridge
