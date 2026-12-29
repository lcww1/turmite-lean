import Passage

/-! Endpoint certificates check every intermediate time, including moves on which
a new trip starts. In a gap the upper supply is still below the lower demand
at both short widths. In the third shell even the upper demand is zero. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {s f : Book} {w a b d p t : ℕ}

def OK (w d p t : ℕ) := PaidBand p (p+1) w d t (fun _ => 0)
def Gap (d p t : ℕ) := ¬ OK 1 d p t ∧ ¬ OK 2 d p t
def Frontier (d p t : ℕ) := (activations 1 (d+p+2) t).card = 0
def WindowOK (d p t : ℕ) (gap : Prop) :=
  OK 3 d p t ∧ (Gap d p t ↔ gap) ∧ (gap → Frontier d p t)

theorem enough (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : (p+1) * demand f w (d+p) ≤ supply s w d) : OK w d p t := by
  rw [← e, ← g, ← demand_eq, ← supply_eq] at h
  exact (Nat.mul_le_mul_left (p+1) (card_le_card (activations_mono w (d+p) hi))).trans
    (h.trans (card_le_card (trips_mono w d lo)))

theorem shortage (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : supply f w d < (p+1) * demand s w (d+p)) : ¬ OK w d p t := by
  rw [← e, ← g, ← demand_eq, ← supply_eq] at h
  intro m
  exact h.not_ge ((Nat.mul_le_mul_left (p+1) (card_le_card (activations_mono w (d+p) lo))).trans
    (m.trans (card_le_card (trips_mono w d hi))))

theorem ordinary {G : Prop} (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (x : ¬ G) (h : (p+1) * demand f 3 (d+p) ≤ supply s 3 d ∧
      ((p+1) * demand f 1 (d+p) ≤ supply s 1 d ∨
       (p+1) * demand f 2 (d+p) ≤ supply s 2 d)) : WindowOK d p t G := by
  refine ⟨enough lo hi e g h.1,⟨fun u => ?_,fun v => (x v).elim⟩,fun v => (x v).elim⟩
  rcases h.2 with y|y
  · exact (u.1 (enough lo hi e g y)).elim
  · exact (u.2 (enough lo hi e g y)).elim

theorem short {G : Prop} (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (x : G) (h : (p+1) * demand f 3 (d+p) ≤ supply s 3 d ∧
      supply f 1 d < (p+1) * demand s 1 (d+p) ∧
      supply f 2 d < (p+1) * demand s 2 (d+p) ∧ demand f 1 (d+p+2) = 0) :
    WindowOK d p t G := by
  obtain ⟨u,v,j,k⟩ := h
  refine ⟨enough lo hi e g u,⟨fun _ => x,fun _ => ⟨shortage lo hi e g v,shortage lo hi e g j⟩⟩,fun _ => ?_⟩
  rw [← g, ← demand_eq] at k
  exact Nat.eq_zero_of_le_zero ((card_le_card (activations_mono 1 (d+p+2) hi)).trans k.le)

theorem finalSpan {G : Prop} (lo : a ≤ t) (e : book a = s) (x : ¬ G)
    (h : Limit p (p+1) d ≤ supply s 3 d ∧ (p+1)*(4*(d+p+2)) ≤ supply s 1 d) :
    WindowOK d p t G := by
  refine ⟨stopped lo e h.1,⟨fun u => ?_,fun v => (x v).elim⟩,fun v => (x v).elim⟩
  have q := h.2
  rw [← e, ← supply_eq] at q
  exact (u.1 ((Nat.mul_le_mul_left (p+1) (single_limit (d+p) t)).trans
     (q.trans (card_le_card (trips_mono 1 d lo))))).elim

def newOwner (d p t : ℕ) :=
  (activations 3 (d+p) (t-1)).card < (activations 3 (d+p) t).card
def critical (d p t : ℕ) := Gap d p t ∧ newOwner d p t

theorem flat {a b : ℕ} (lo : a < t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : demand f 3 (d+p) = demand s 3 (d+p)) : ¬ newOwner d p t := by
  rw [← e, ← g, ← demand_eq, ← demand_eq] at h
  have y := card_le_card (activations_mono 3 (d+p) (show a ≤ t-1 by omega))
  have z := card_le_card (activations_mono 3 (d+p) hi)
  unfold newOwner
  omega

theorem rise {t : ℕ} (e : book (t-1) = s) (g : book t = f)
    (h : demand s 3 (d+p) < demand f 3 (d+p)) : newOwner d p t := by
  rw [← e, ← g, ← demand_eq, ← demand_eq] at h
  exact h

structure Tally where
  homeId : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  deriving DecidableEq

noncomputable def summary (d p t : ℕ) : Tally :=
  ⟨entries 0 t,(activations 1 (d+p) t).card,(activations 2 (d+p) t).card,
    (activations 3 (d+p) t).card,(trips 1 d t).card,(trips 2 d t).card,(trips 3 d t).card⟩

noncomputable def inspect (s : Book) (d p : ℕ) : Tally :=
  ⟨idOf s.s,demand s 1 (d+p),demand s 2 (d+p),demand s 3 (d+p),
   supply s 1 d,supply s 2 d,supply s 3 d⟩

theorem inspect_eq (e : book t = s) (d p : ℕ) : summary d p t = inspect s d p := by
  unfold summary inspect
  rw [← e,number,demand_eq,demand_eq,demand_eq,supply_eq,supply_eq,supply_eq]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
