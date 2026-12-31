import Paired.History
import Paired.Locked
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite-history statements on physical tapes and explicit constants. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

variable {v : Word} {a k t n m : ℕ} {p : Trace}

theorem History.tail (H : History p k t) (j b : ℕ) :
    p ∈ Gap (k+j) b ↔ drop t p ∈ Gap j b := by
  induction H generalizing j with
  | start => rw [drop_zero,Nat.zero_add]
  | @extend k t n H A ih =>
    rw [show k+1+j = k+(j+1) by omega,ih,A.skip]

theorem History.duration_eq (H : History p k t) (A : Lap p t n) :
    duration k p = (n : ℝ≥0∞) := by
  apply Exact.value
  intro b
  exact (H.tail 0 b).trans (A.exact b)

theorem clear_after_pairs (V : Both v) (x : Tape) (ha : a < size v) (free : tag v a = none)
    (H : History (poses V a x) (2*k) t) :
    ∃ l : Book, Clear l ∧ IsCertificate v (frame V a x t).opening l := by
  induction k generalizing t with
  | zero =>
    rw [Nat.mul_zero] at H
    cases H
    exact ⟨fun _ => 0,⟨rfl,fun _ => rfl⟩,zero_key V x free⟩
  | succ k ih =>
    rw [Nat.mul_succ] at H
    cases H with
    | extend H' B =>
      cases H' with
      | extend H'' A =>
        obtain ⟨l,Z,K⟩ := ih H''
        obtain ⟨r,C,_,K'⟩ := lift_lap V x ha A K
        obtain ⟨s,D,Y,K''⟩ := lift_lap V x ha B K'
        exact ⟨_,(pair_flips Z C D Y).2,K''⟩

variable (V : Both v)

include V in
theorem physical_pair (ha : a < size v) (free : tag v a = none) (u : ℕ → Ranks v)
    (H : History (actual a u) (2*k) t) (A : Lap (actual a u) t n)
    (B : Lap (actual a u) (t+n) m) :
    SamePort (actual a u) t n m ∧ duration (2*k) (actual a u) = (n : ℝ≥0∞) ∧
      duration (2*k+1) (actual a u) = (m : ℝ≥0∞) := by
  refine ⟨?_,H.duration_eq A,(H.extend A).duration_eq B⟩
  rw [actual_eq V ha] at H A B ⊢
  let x : Tape := fun i => turnOf (u i)
  obtain ⟨l,Z,K⟩ := clear_after_pairs V x ha free H
  obtain ⟨r,C,_,K'⟩ := lift_lap V x ha A K
  obtain ⟨s,D,Y,_⟩ := lift_lap V x ha B K'
  exact (pair_flips Z C D Y).1

include V in
theorem physical_first_two (ha : a < size v) (free : tag v a = none)
    (u : ℕ → Ranks v) (A : Lap (actual a u) 0 n) (B : Lap (actual a u) n m) :
    SamePort (actual a u) 0 n m ∧ m ≤ n ∧
    ∀ i, i < m → ∃ j, j < n ∧ actual a u (n+i) = actual a u j := by
  rw [actual_eq V ha] at A B ⊢
  exact first_two V (fun i => turnOf (u i)) ha free A B

theorem odd_port {r : Cell → Rotor} (C : Circuit p t n r) {j : ℤ}
    (h : p (t+n/2) = exitPort j) : j % 2 = 1 := by
  have P := proper_follow r (n/2)
  rw [← C.track _ (by omega), h] at P
  simp [Proper,exitPort] at P
  omega

theorem fair_right (bal : Balanced v) : mass v {Rotor.right} = 1/2 := by
  have len (l : List Rotor) : l.count .left + l.count .right = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp <;> omega
  have total := len v.turns
  unfold Ports.Balanced at bal
  rw [mass_single,ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
    (pos v) (ENNReal.natCast_ne_top _)]
  norm_cast
  omega

theorem reset_probability (bal : Balanced v) : iid v front = 1/16 := by
  unfold iid front
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [fair_right bal,Finset.prod_const,Finset.card_range]
  norm_num [div_eq_mul_inv,← ENNReal.inv_pow]

theorem cap_formula (B : ℕ) : cap B = 4 + 4*(2*B+3)^2 := by
  have len {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (h : ∀ x, (f x).length = k) :
      (l.flatMap f).length = l.length*k := by
    induction l with
    | nil => simp
    | cons a l ih => simp [h,ih,Nat.add_mul,add_comm]
  unfold cap box
  rw [len _ _ ((coords (B+1)).length*4) (fun a => len _ _ 4 (fun _ => rfl))]
  simp only [coords,List.length_map,List.length_range]
  ring

end
end TurmiteLean.Redraw.Probability.Paired
