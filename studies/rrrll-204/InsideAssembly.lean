import NewAssembly
import Inside
import InsideThreshold

namespace WordAnt.Interior
open Sharp Discount
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem extendsOld (i : ℕ) (r : Row) (e : Tighter.lookup i = some r) : lookup i = some r := by
  rw [lookup,cond_eq_ite]
  split
  · exact e
  next no =>
    have h : 3000000 ≤ i := by
      unfold Nat.blt at no
      exact le_of_not_gt (fun m => no (Nat.ble_eq_true_of_le m))
    rw [Tighter.lookup,cond_eq_ite,ite_eq_right] at e
    swap
    · unfold Nat.blt
      intro y
      have := Nat.le_of_ble_eq_true y
      omega
    rw [Discount.far Tighter.addition _ _ rfl (by omega)] at e
    simp [nth] at e

theorem combined (old : Safe Tighter.lookup) (checked : more.all (validAll lookup) = true) : Safe lookup := by
  intro i r e
  rw [lookup,cond_eq_ite] at e
  split at e
  · exact Tighter.transportNew extendsOld le_rfl (old e)
  · exact nth_valid (Blocks.get_all rfl checked _ _) e

theorem gates : Gates lookup := by
  intro side v hv
  cases side <;> rcases hv with rfl|rfl
  · exact ⟨3000001,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨3000003,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨3000000,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨3000002,_,rfl,by decide +kernel,by decide +kernel⟩

def reserves (l : List Row) := l.all adequate

theorem extraLow : more.all reserves = true := by decide +kernel

theorem safeBudget {i : ℕ} {r : Row} (e : lookup i = some r) : adequate r = true := by
  have aux {l : List Row} {j : ℕ} (k : reserves l = true) (h : nth l j = some r) : adequate r = true := by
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
  · simp [adequate,Tighter.safeBudget e]
  · exact aux (Blocks.get_all rfl extraLow _ _) e

theorem verifiedOf (old : Safe Tighter.lookup) (checked : more.all (validAll lookup) = true) : Verified lookup :=
  ⟨combined old checked,gates,safeBudget⟩

end WordAnt.Interior
