import PayAsRead
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-- Check each positive power of two once. The charge covers the entire
interval up to the following checkpoint, capped by the physical limit. -/
def ReachesAt (a m t : ℕ) := m ≤ (activations 1 a t).card ∧
    ∀ u < t, (activations 1 a u).card < m

def Dyadic (p : ℕ) := ∀ d r t, ReachesAt (d+p) (2^r) t →
    min (2^(r+1)-1) (4*(d+p+2)) ≤ fees d t

theorem dyadic_local {p : ℕ} (h : Dyadic p) (d t : ℕ) :
    (activations 1 (d+p) t).card ≤ fees d t := by
  let n := (activations 1 (d+p) t).card
  by_cases e : n = 0
  · exact e.le.trans (Nat.zero_le _)
  let r := Nat.log 2 n
  have lo : 2^r ≤ n := Nat.pow_log_le_self 2 e
  have hi : n < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) n
  have ex : ∃ v, 2^r ≤ (activations 1 (d+p) v).card := ⟨t,lo⟩
  have k : ReachesAt (d+p) (2^r) (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun u l => lt_of_not_ge (Nat.find_min ex l)⟩
  exact (le_min (show n ≤ 2^(r+1)-1 by omega) (single_limit _ _)).trans
    ((h d r _ k).trans (card_le_card (trips_mono 1 d (Nat.find_min' ex lo))))

/-- Telescope even over several layers at once. -/
theorem by_band {p q c t : ℕ} (pos : 0 < q)
    (h : ∀ d, 0 < (leaders (d+p) t).card →
        (leaders (d+q+p) t).card ≤ c * (reached (d+q) t).card →
        (leaders (d+p) t).card ≤ c * (reached d t).card) (d : ℕ) :
    (leaders (d+p) t).card ≤ c * (reached d t).card := by
  let n := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ b i : ℕ, n ≤ i+b → (leaders (i+p) t).card ≤ c * (reached i t).card from
    this n d (by omega)
  intro b
  induction b with
  | zero =>
    intro i e
    by_contra! v
    obtain ⟨z,k⟩ := card_pos.mp (show 0 < (leaders (i+p) t).card by omega)
    obtain ⟨a,w⟩ := (lead_cut _).mp k
    have l : shell z ≤ n := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) a
    omega
  | succ b ih =>
    intro i e
    by_cases l : 0 < (leaders (i+p) t).card
    · exact h i l (ih (i+q) (by omega))
    omega

theorem dyadic_shifted {p : ℕ} (h : Dyadic p) : ShiftedC p 1 0 := by
  intro d t
  rw [Nat.add_zero]
  apply by_band (q:=1) (by decide)
  intro i _ ih
  rw [show i+1+p=i+p+1 by omega] at ih
  have a := dyadic_local h i t
  unfold fees at a
  have := split_faces 1 (i+p) t
  have := split_supply 1 i t
  omega

def CoarseDrop (p q : ℕ) := 0 < q ∧ ∀ d t,
  (0 < (leaders (d+p) t).card → 2*(reached (d+q) t).card ≤ (reached d t).card) ∧
   2*(activations q (d+p) t).card ≤ (reached d t).card

theorem coarse_shifted {p q : ℕ} (h : CoarseDrop p q) : ShiftedC p 1 0 := by
  intro d t
  rw [Nat.add_zero]
  apply by_band h.1
  intro i a ih
  obtain ⟨b,c⟩ := h.2 i t
  have := b a
  have k := split_faces q (i+p) t
  rw [show i+p+q=i+q+p by omega] at k
  omega

theorem renew_alone {p c b : ℕ}
    (h : ∀ t, (leaders p t).card ≤ c * (reached 0 t).card + b) : Renew := by
  intro s
  obtain ⟨t,w⟩ := (unbounded_R.eventually (eventually_gt_atTop (p+3+c*entries 0 s+b))).exists
  have r := radial_lower p t
  have a := h t
  have l : entries 0 s < entries 0 t := by
    by_contra! u
    have := Nat.mul_le_mul_left c ((previous 0 t).trans u)
    omega
  obtain ⟨u,x,_,v,_⟩ := last_in l
  exact ⟨u,x,v⟩

#print axioms dyadic_shifted
#print axioms coarse_shifted
#print axioms renew_alone

end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
