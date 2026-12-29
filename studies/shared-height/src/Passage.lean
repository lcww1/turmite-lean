import TripReplay
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical

deriving instance DecidableEq for Fast.State
deriving instance DecidableEq for Book

def advanceBy (a : Book) : ℕ → Book
| 0 => a
| n+1 => stepBook (advanceBy a n)

theorem from_checkpoint {s : ℕ} {b : Book} (h : book s = b) (n : ℕ) :
    book (s+n) = advanceBy b n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [← Nat.add_assoc,book,ih,advanceBy]

theorem joined {s n : ℕ} {b c : Book} (h : book s = b) (g : advanceBy b n = c) :
    book (s+n) = c := (from_checkpoint h _).trans g

def supply (b : Book) (w d : ℕ) := hit b.prior d - hit b.prior (d+w)
noncomputable def demand (b : Book) (w d : ℕ) :=
  (((box (d+w+1)).filter fun z => d+1 < shell z ∧ 3 < Fast.atSite b.s.b z).image outer).card

theorem supply_eq (w d t : ℕ) : (trips w d t).card = supply (book t) w d := by
  unfold supply
  rw [balance,balance]
  have := split_supply w d t
  omega

theorem demand_eq (w d t : ℕ) : (activations w d t).card = demand (book t) w d := by
  rw [Fast.real_band]
  unfold demand
  rw [state]
  rfl

theorem covered {a b t p q d : ℕ} {s f : Book}
    (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : q * demand f 3 (d+p) ≤ supply s 3 d) :
    PaidBand p q 3 d t (fun _ => 0) := by
  rw [← e, ← g, ← demand_eq, ← supply_eq] at h
  exact (Nat.mul_le_mul_left q (card_le_card (activations_mono 3 (d+p) hi))).trans
    (h.trans (card_le_card (trips_mono 3 d lo)))

theorem stopped {a t p q d : ℕ} {s : Book}
    (lo : a ≤ t) (e : book a = s)
    (h : Limit p q d ≤ supply s 3 d) :
    PaidBand p q 3 d t (fun _ => 0) := by
  rw [← e, ← supply_eq] at h
  exact forever lo h

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
