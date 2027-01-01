import ProfileCuts
import SealedSmall
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! A width-w block can spend one more exact peak only while the
next shell is empty. Then the enlarged block has identical demand.
The inner seven cuts use the existing unconditional three-wide lemmas. -/
def WBridge (w p d t : ℕ) := (p+1) * (activations w (d+p) t).card ≤
  (trips w d t).card + if (activations 1 (d+p+w) t).card = 0 then fees (d+w) t else 0

theorem block {w p d t : ℕ} (pos : 0 < w) (h : WBridge w p d t) (bonus : ℕ → ℕ) :
    ∃ l, 0 < l ∧ PaidBand p (p+1) l d t bonus := by
  unfold WBridge at h
  split at h
  next e =>
    refine ⟨w+1,by omega,?_⟩
    have dm : (activations (w+1) (d+p) t).card = (activations w (d+p) t).card := by
      have a := split_faces w (d+p) t
      have b := split_faces 1 (d+p+w) t
      have c := split_faces (w+1) (d+p) t
      rw [← Nat.add_assoc] at c
      omega
    have a := split_supply w d t
    have b := split_supply 1 (d+w) t
    have c := split_supply (w+1) d t
    rw [← Nat.add_assoc] at c
    unfold fees at h
    unfold PaidBand
    rw [dm];omega
  next =>
    exact ⟨w,pos,by unfold PaidBand;omega⟩

theorem chain_any {p q t : ℕ} {bonus reserve : ℕ → ℕ}
    (escrow : ∀ d w, 0 < w → bonus d + reserve (d+w) ≤ reserve d)
    (h : ∀ d, ∃ w, 0 < w ∧ PaidBand p q w d t bonus) (d : ℕ) :
    q * (leaders (d+p) t).card ≤ (reached d t).card + reserve d := by
  let top := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ n d, top ≤ d+n →
      q * (leaders (d+p) t).card ≤ (reached d t).card + reserve d from
    this top d (by omega)
  intro n
  induction n with
  | zero =>
    intro d b
    have eq : leaders (d+p) t = ∅ := by
      refine eq_empty_of_forall_notMem fun z m => ?_
      obtain ⟨v,g⟩ := (lead_cut _).mp m
      have e : shell z ≤ top := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) v
      omega
    simp [eq]
  | succ n ih =>
    intro d b
    obtain ⟨w,hpos,c⟩ := h d
    have a := ih (d+w) (by omega)
    unfold PaidBand at c
    have v := congrArg (q * ·) (split_faces w (d+p) t)
    rw [Nat.mul_add, show d+p+w=d+w+p by omega] at v
    have := split_supply w d t
    have := escrow d w hpos
    omega

theorem wbridge_ok {w : ℕ} (pos : 0 < w)
    (h : ∀ i ≥ 7, ∀ t, WBridge w 0 i t ∧ WBridge w 1 i t) (d t : ℕ) :
    Allow 2 d t ∧ Enough d t := by
  constructor
  · have a (i : ℕ) : ∃ k, 0 < k ∧ PaidBand 0 1 k i t grant := by
      by_cases b : i < 7
      · exact ⟨3,by decide,sevenA b t⟩
      exact block pos (h i (by omega) t).1 grant
    have r := chain_any (reserve:=fun i => if i≤1 then 2 else 0)
      (by intro i v b;unfold grant;split_ifs <;> omega) a d
    unfold Allow
    simp only [Nat.add_zero,Nat.one_mul] at r
    split_ifs at r <;> omega
  · have a (i : ℕ) : ∃ k, 0 < k ∧ PaidBand 1 2 k i t (fun _ => 0) := by
      by_cases b : i < 7
      · exact ⟨3,by decide,sevenB b t⟩
      exact block pos (h i (by omega) t).2 _
    exact chain_any (reserve:=fun _ => 0) (by simp) a d

theorem wbridge_result {w : ℕ} (pos : 0 < w)
    (h : ∀ i ≥ 7, ∀ t, WBridge w 0 i t ∧ WBridge w 1 i t) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply consequenceC (p:=0) (c:=1) (b:=2)
  intro d t
  simpa [Allow] using (wbridge_ok pos h d t).1

/-- The two observed dyadic misses are confined to shells already
settled by direct second-read comparisons. Use powers of two from 12. -/
def LateDyadic := ∀ d ≥ 9, ∀ r t, ReachesAt (d+1) (2^r) t →
    min (2^(r+1)-1) (4*(d+3)) ≤ fees d t

theorem hybrid (h : LateDyadic) : ShiftedC 1 1 0 := by
  intro d t
  rw [Nat.add_zero]
  apply by_band (q:=1) (by decide)
  intro i _ ih
  have a : (activations 1 (i+1) t).card ≤ fees i t := by
    by_cases low : i < 9
    · have x := sealed_small i low t
      have u := booked (i+1) t
      have v := saved_step (i+3) t
      unfold Covered at x
      have m := card_le_card (activations_mono 1 (i+1) (Nat.le_succ t))
      have b : (saved (i+3) t).card ≤ fees i t := by omega
      exact m.trans (u.trans b)
    let n := (activations 1 (i+1) t).card
    by_cases e : n = 0
    · exact e.le.trans (Nat.zero_le _)
    let r := Nat.log 2 n
    have lo : 2^r ≤ n := Nat.pow_log_le_self 2 e
    have hi : n < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) n
    have ex : ∃ v, 2^r ≤ (activations 1 (i+1) v).card := ⟨t,lo⟩
    have k : ReachesAt (i+1) (2^r) (Nat.find ex) :=
      ⟨Nat.find_spec ex,fun u l => lt_of_not_ge (Nat.find_min ex l)⟩
    exact (le_min (show n ≤ 2^(r+1)-1 by omega) (single_limit _ _)).trans
      ((h i (by omega) r _ k).trans (card_le_card (trips_mono 1 i (Nat.find_min' ex lo))))
  unfold fees at a
  have := split_faces 1 (i+1) t
  have := split_supply 1 i t
  omega
#print axioms wbridge_ok
#print axioms wbridge_result
#print axioms hybrid

end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
