import Future
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical

/-! One comparison per shell, with a fixed offset. No hypothesis about
recurrence, and no dependence on a limiting frequency. -/
namespace FirstShell

def OpensAt (a t : ℕ) :=
  0 < (activations 1 a t).card ∧ ∀ u < t, (activations 1 a u).card = 0

def Test (p : ℕ) :=
  ∀ d t, OpensAt (d+p) t → 4*(d+p+2) ≤ fees d t

theorem local_bound {p : ℕ} (h : Test p) (d t : ℕ) :
    (activations 1 (d+p) t).card ≤ fees d t := by
  by_cases z : (activations 1 (d+p) t).card = 0
  · omega
  have ex : ∃ u, 0 < (activations 1 (d+p) u).card := ⟨t,Nat.pos_of_ne_zero z⟩
  have a : OpensAt (d+p) (Nat.find ex) :=
    ⟨Nat.find_spec ex, fun u b => Nat.eq_zero_of_not_pos (Nat.find_min ex b)⟩
  have e : Nat.find ex ≤ t := Nat.find_min' ex (Nat.pos_of_ne_zero z)
  exact (single_limit _ _).trans ((h d _ a).trans (card_le_card (trips_mono 1 _ e)))

def Shifted (p : ℕ) := ∀ d t, (leaders (d+p) t).card ≤ (reached d t).card

theorem combine {p : ℕ} (h : Test p) : Shifted p := by
  intro d t
  let n := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ b i : ℕ, n ≤ i+b → (leaders (i+p) t).card ≤ (reached i t).card from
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
    have x := local_bound h i t
    unfold fees at x
    have := split_supply 1 i t
    omega

theorem consequence {p : ℕ} (h : Shifted p) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  constructor
  · intro s
    obtain ⟨t,w⟩ := (unbounded_R.eventually (eventually_gt_atTop (0+p+3+entries 0 s))).exists
    have a := radial_lower (0+p) t
    have b := h 0 t
    have := previous 0 t
    obtain ⟨u,l,_,v,_⟩ := last_in (s:=s) (t:=t) (by omega)
    exact ⟨u,l,v⟩
  apply Budget.budget_iff.mp
  apply many p 1
  intro t _ d
  have x := h d t
  have a := thirds_upper (d+p) t
  have b := two_sites (d+p) t
  have c := twice d t
  omega

theorem one_test (p : ℕ) (h : Test p) :
    Shifted p ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  ⟨combine h,consequence (combine h)⟩

end FirstShell
#print axioms FirstShell.one_test
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
