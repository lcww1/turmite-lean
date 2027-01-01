import BlockGuard
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-- The bridge budget can worsen only when demand increases or the
first activation of the adjoining shell removes the extra peak. -/
def Signal (w p d t : ℕ) :=
    (activations w (d+p) t).card < (activations w (d+p) (t+1)).card ∨
    ((activations 1 (d+p+w) t).card = 0 ∧ 0 < (activations 1 (d+p+w) (t+1)).card)

theorem bridge_events (w p d : ℕ) :
    (∀ t, WBridge w p d t) ↔ (∀ t, Signal w p d t → WBridge w p d (t+1)) := by
  constructor
  · exact fun h t _ => h (t+1)
  intro h t
  induction t with
  | zero =>
    have e : leaders (d+p) 0 = ∅ := by simp [leaders,thirds,band,sitesRead]
    simp [WBridge,activations,e]
  | succ t ih =>
    by_cases s : Signal w p d t
    · exact h t s
    unfold Signal at s
    have a := Nat.mul_le_mul_left (p+1) (le_of_not_gt (not_or.mp s).1)
    have b : (trips w d t).card ≤ (trips w d (t+1)).card := card_le_card (trips_mono w d (Nat.le_succ t))
    have c : fees (d+w) t ≤ fees (d+w) (t+1) := card_le_card (trips_mono 1 _ (Nat.le_succ t))
    unfold WBridge at *
    split_ifs at * <;> omega

theorem bridge_reduction {w : ℕ} (pos : 0 < w)
    (h : ∀ d ≥ 7, ∀ p ≤ 1, ∀ t, Signal w p d t → WBridge w p d (t+1)) :
    (∀ d t, Allow 2 d t ∧ Enough d t) ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  have a (d : ℕ) (lo : 7 ≤ d) (t : ℕ) : WBridge w 0 d t ∧ WBridge w 1 d t :=
    ⟨(bridge_events _ _ _).mpr (h _ lo 0 (by decide)) t,
     (bridge_events _ _ _).mpr (h _ lo 1 (by decide)) t⟩
  exact ⟨wbridge_ok pos a,wbridge_result pos a⟩

/-! A different relaxation of the profile test. Ignore low cuts.
Check both inequalities only when a new leader above the cut appears.
Neither an intervening trip with high peak nor a decrease of a ratio
between such observations can break an already proved bound. -/
def HighEvents (a p q : ℕ) := 0 < q ∧ ∀ d ≥ a, ∀ t,
    (leaders (d+p) t).card < (leaders (d+p) (t+1)).card →
      2 * (reached (d+q) (t+1)).card ≤ (reached d (t+1)).card ∧
      2 * (activations q (d+p) (t+1)).card ≤ (reached d (t+1)).card

theorem high_local {a p q : ℕ} (h : HighEvents a p q) (t : ℕ) :
    ∀ d ≥ a, (leaders (d+p) t).card ≤ (reached d t).card := by
  induction t with
  | zero =>
    intro d _
    simp [leaders,thirds,band,sitesRead]
  | succ t prior =>
    let top := ∑ z ∈ leaders 0 (t+1), shell z
    suffices ∀ n d, a ≤ d → top ≤ d+n →
        (leaders (d+p) (t+1)).card ≤ (reached d (t+1)).card from
      fun d u => this top d u (by omega)
    intro n
    induction n with
    | zero =>
      intro d lo b
      have eq : leaders (d+p) (t+1) = ∅ := by
        refine eq_empty_of_forall_notMem fun z m => ?_
        obtain ⟨v,g⟩ := (lead_cut _).mp m
        have e : shell z ≤ top := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) v
        omega
      simp [eq]
    | succ n ih =>
      intro d lo b
      by_cases v : (leaders (d+p) t).card < (leaders (d+p) (t+1)).card
      · have pos := h.1
        obtain ⟨x,y⟩ := h.2 d lo t v
        have u := ih (d+q) (by omega) (by omega)
        have f := split_faces q (d+p) (t+1)
        rw [show d+p+q=d+q+p by omega] at f
        omega
      exact (le_of_not_gt v).trans ((prior d lo).trans (card_le_card (reaches_mono _ (Nat.le_succ t))))

theorem high_result {a p q : ℕ} (h : HighEvents a p q) :
    ShiftedC (a+p) 1 0 ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  have z : ShiftedC (a+p) 1 0 := by
    intro d t
    rw [←Nat.add_assoc,Nat.one_mul,Nat.add_zero]
    exact (high_local h t (d+a) (by omega)).trans (card_le_card (deeper (by omega)))
  exact ⟨z,consequenceC z⟩
#print axioms bridge_reduction
#print axioms high_result

end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
