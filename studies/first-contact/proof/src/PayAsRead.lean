import OldTrips
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! Demand is assessed on actual activations. An additive allowance can
be exchanged for extra distance because there can be no skipped shell. -/
def PerBirth (p c : ℕ) := ∀ d t,
  (activations 1 (d+p) t).card < (activations 1 (d+p) (t+1)).card →
  (activations 1 (d+p) (t+1)).card ≤ c * fees d t

def ShiftedC (p c b : ℕ) := ∀ d t,
  (leaders (d+p) t).card ≤ c * (reached d t).card + b

theorem shell_bound {p c : ℕ} (h : PerBirth p c) (d t : ℕ) :
    (activations 1 (d+p) t).card ≤ c * fees d t := by
  induction t with
  | zero =>
    have e : (activations 1 (d+p) 0).card = 0 := by
      apply (empty_iff _ _).mpr
      intro i l
      rw [show i=0 by omega]
      have k : row 0 = 0 := by decide +kernel
      omega
    omega
  | succ t ih =>
    by_cases a : (activations 1 (d+p) t).card < (activations 1 (d+p) (t+1)).card
    · exact (h d t a).trans (Nat.mul_le_mul_left c (card_le_card (trips_mono 1 d (Nat.le_succ t))))
    exact (le_of_not_gt a).trans (ih.trans (Nat.mul_le_mul_left c (card_le_card (trips_mono 1 d (Nat.le_succ t)))))

theorem combine {p c : ℕ} (h : PerBirth p c) : ShiftedC p c 0 := by
  intro d t
  rw [Nat.add_zero]
  let n := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ b i : ℕ, n ≤ i+b → (leaders (i+p) t).card ≤ c * (reached i t).card from
    this n d (by omega)
  intro b
  induction b with
  | zero =>
    intro i e
    have z : leaders (i+p) t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v b
      obtain ⟨a,k⟩ := (lead_cut _).mp b
      have l : shell v ≤ n := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) a
      omega
    simp [z]
  | succ b ih =>
    intro i e
    have z := ih (i+1) (by omega)
    have m := split_faces 1 (i+p) t
    rw [show i+p+1=i+1+p by omega] at m
    have x := shell_bound h i t
    unfold fees at x
    have := congrArg (c * ·) (split_supply 1 i t)
    rw [Nat.mul_add] at this
    omega


theorem strip {d t b : ℕ} (m : 0 < (leaders (d+b) t).card) :
    (leaders (d+b) t).card + b ≤ (leaders d t).card := by
  induction b generalizing d with
  | zero => simp
  | succ i ih =>
    rw [show d+(i+1)=d+1+i by omega] at m ⊢
    have x := ih m
    have a : 0 < (activations 1 d t).card := by
      obtain ⟨z,h⟩ := card_pos.mp m
      obtain ⟨j,v,k⟩ := visited h
      have e := ((lead_cut _).mp h).2
      exact crossed v (by omega)
    have := split_faces 1 d t
    omega

theorem absorb {p c b : ℕ} (h : ShiftedC p c b) : ShiftedC (p+b) c 0 := by
  intro d t
  rw [← Nat.add_assoc]
  by_cases x : 0 < (leaders (d+p+b) t).card
  · have := strip (d:=d+p) (b:=b) x
    have := h d t
    omega
  omega

theorem consequenceC {p c b : ℕ} (h : ShiftedC p c b) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  constructor
  · intro s
    obtain ⟨t,w⟩ := (unbounded_R.eventually
      (eventually_gt_atTop (0+p+3+c*entries 0 s+b))).exists
    have r := radial_lower (0+p) t
    have a := h 0 t
    have l : entries 0 s < entries 0 t := by
      by_contra! u
      have := Nat.mul_le_mul_left c ((previous 0 t).trans u)
      omega
    obtain ⟨u,x,_,v,_⟩ := last_in l
    exact ⟨u,x,v⟩
  apply Budget.budget_iff.mp
  apply many (p+b) c
  intro t _ d
  have x := absorb h d t
  have a := thirds_upper (d+(p+b)) t
  have k := two_sites (d+(p+b)) t
  have f := Nat.mul_le_mul_left c (twice d t)
  rw [← Nat.mul_assoc,Nat.mul_comm c 2,Nat.mul_assoc] at f
  rw [Nat.mul_assoc]
  omega

theorem result {p c : ℕ} (h : PerBirth p c) :
    ShiftedC p c 0 ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  ⟨combine h,consequenceC (combine h)⟩
#print axioms result
#print axioms consequenceC
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
