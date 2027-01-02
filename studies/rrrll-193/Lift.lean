import Discount
import SharpFollow

namespace WordAnt.Discount
open Sharp
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {l l' : ℕ → Option Row}

theorem biggerL (ext : ∀ i r, l i = some r → l' i = some r)
    {a k m v w c c' x y} (hc : c ≤ c') (h : turnL l a k m v w c x = some y) :
    turnL l' a k m v w c' x = some y := by
  unfold turnL at *
  simp only [cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true] at *
  split at h
  next u =>
    rw [ite_eq_left u]
    cases e : close (m.set v k) with
    | none => rw [e] at h; exact h
    | some m1 =>
      rw [e] at h
      simp only at h ⊢
      split at h
      next cond =>
        have new : has a (across k + 4) = true ∨ Nat.ble 78 (c' + 18) = true := by
          refine cond.imp_right fun q => Nat.ble_eq_true_of_le ?_
          have := Nat.le_of_ble_eq_true q
          omega
        rw [ite_eq_left new]
        split at h
        next u => rwa [ite_eq_left u]
        next u =>
          rw [ite_eq_right u]
          cases x with
          | nil => contradiction
          | cons i rest =>
            simp only at h ⊢
            cases e : l i with
            | none => rw [e] at h; contradiction
            | some r =>
              rw [e] at h
              rw [ext _ _ e]
              simp only at h ⊢
              split at h
              next ok =>
                have b := Nat.le_of_ble_eq_true ok.1
                rw [ite_eq_left (And.intro (Nat.ble_eq_true_of_le (show r.c ≤ c' + 18 by omega)) ok.2)]
                exact h
              next => contradiction
      next => contradiction
  next u => rwa [ite_eq_right u]

theorem transport (ext : ∀ i r, l i = some r → l' i = some r)
    {a fuel k m c c' x} (hc : c ≤ c') (h : go l a fuel k m c x = true) :
    test l' a fuel k m c' x = true := by
  induction fuel generalizing k m c c' x with
  | zero => simp [go] at h
  | succ fuel ih =>
    rw [go] at h
    rw [test]
    cases e : close m with
    | none => rfl
    | some m1 =>
      rw [e] at h
      simp only at h ⊢
      cases p : turnL l a k m1 1 2 c x with
      | none => rw [p] at h; contradiction
      | some y =>
        rw [p] at h
        rw [biggerL ext hc p]
        simp only at h ⊢
        cases q : turnL l a k m1 2 3 c y with
        | none => rw [q] at h; contradiction
        | some z =>
          rw [q] at h
          rw [biggerL ext hc q]
          simp only [cond_eq_ite] at h ⊢
          split
          · rfl
          next u =>
            rw [ite_eq_right u] at h
            cases d : close (m1.set 1 k) with
            | none => rfl
            | some m2 =>
              rw [d] at h
              simp only at h ⊢
              split at h
              next le =>
                have := Nat.le_of_ble_eq_true le
                have : debit a k ≤ 13 := by unfold debit; rw [cond_eq_ite]; split <;> omega
                rw [ite_eq_left (Nat.ble_eq_true_of_le (show debit a k ≤ c' by omega))]
                exact ih (by omega) h
              next => contradiction

theorem nth_valid {look : Nat → Option Row} {l : List Row} (h : validAll look l = true) {i : Nat} {r : Row}
    (e : nth l i = some r) : valid look r = true := by
  induction l generalizing i with
  | nil => simp [nth] at e
  | cons q l ih =>
    simp only [validAll, cond_eq_ite] at h
    split at h
    · cases i with
      | zero => simp only [nth, Option.some.injEq] at e; subst e; assumption
      | succ i => exact ih h e
    · simp at h


end WordAnt.Discount
