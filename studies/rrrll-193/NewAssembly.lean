import Final
import Growth
import NewTrack
namespace WordAnt.Tighter
open Sharp Discount
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {l l' : ℕ → Option Row}

theorem transportNew (ext : ∀ i r, l i = some r → l' i = some r)
    {a fuel k m c c' x} (hc : c ≤ c') (h : test l a fuel k m c x = true) :
    test l' a fuel k m c' x = true := by
  induction fuel generalizing k m c c' x with
  | zero => simp [test] at h
  | succ fuel ih =>
    rw [test] at h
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
                rw [ite_eq_left (Nat.ble_eq_true_of_le (show debit a k ≤ c' by omega))]
                exact ih (by omega) h
              next => contradiction

theorem extendsOld (i : ℕ) (r : Row) (e : Discount.lookup i = some r) : lookup i = some r := by
  rw [lookup,cond_eq_ite]
  split
  · exact e
  next no =>
    have h : 2000000 ≤ i := by
      unfold Nat.blt at no
      exact le_of_not_gt (fun m => no (Nat.ble_eq_true_of_le m))
    rw [Discount.lookup,cond_eq_ite,ite_eq_right] at e
    swap
    · unfold Nat.blt
      intro y
      have := Nat.le_of_ble_eq_true y
      omega
    rw [Discount.far Discount.extra _ _ rfl (by omega)] at e
    simp [nth] at e

theorem combined (checked : addition.all (validAll lookup) = true) : Safe lookup := by
  intro i r e
  rw [lookup,cond_eq_ite] at e
  split at e
  · exact transportNew extendsOld le_rfl (Discount.verified.safe e)
  · exact nth_valid (Blocks.get_all rfl checked _ _) e

theorem gates : Gates lookup := by
  intro side v hv
  cases side <;> rcases hv with rfl|rfl
  · exact ⟨2000001,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨2000003,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨2000000,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨2000002,_,rfl,by decide +kernel,by decide +kernel⟩

def reserves (l : List Row) := l.all enough

theorem firstLow : blocks.all reserves = true := by decide +kernel
theorem secondLow : Discount.extra.all reserves = true := by decide +kernel
theorem extraLow : addition.all reserves = true := by decide +kernel

theorem safeBudget {i : ℕ} {r : Row} (e : lookup i = some r) : enough r = true := by
  have aux {l : List Row} {j : ℕ} (k : reserves l = true) (h : nth l j = some r) : enough r = true := by
    apply List.all_eq_true.mp k
    clear k
    induction l generalizing j with
    | nil => simp [nth] at h
    | cons u l ih =>
      cases j with
      | zero => simp only [nth, Option.some.injEq] at h; subst u; exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih h)
  rw [lookup,cond_eq_ite] at e
  split at e
  · rw [Discount.lookup,cond_eq_ite] at e
    split at e
    · exact aux (Blocks.get_all rfl firstLow _ _) e
    · exact aux (Blocks.get_all rfl secondLow _ _) e
  · exact aux (Blocks.get_all rfl extraLow _ _) e

theorem verifiedOf (checked : addition.all (validAll lookup) = true) : Verified lookup :=
  ⟨combined checked,gates,safeBudget⟩

end WordAnt.Tighter
