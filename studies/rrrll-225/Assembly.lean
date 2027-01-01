import Result
import Extra
import Lift
import Threshold
namespace WordAnt.Discount
open Sharp
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 6000

def emptyRight : Blocks → Bool
  | .x => true
  | .l _ => false
  | .n _ v => emptyRight v

theorem far (t : Blocks) (a b : ℕ) (h : emptyRight t = true) (k : 2*a ≤ b) :
    t.get a b = [] := by
  induction t generalizing a b with
  | x => rfl
  | l => contradiction
  | n u v _ ih =>
    rw [Blocks.get,cond_eq_ite,ite_eq_right]
    · exact ih _ _ h (by omega)
    · unfold Nat.blt
      intro y
      have := Nat.le_of_ble_eq_true y
      omega

theorem extendsOld (i : ℕ) (r : Row) (e : Sharp.look i = some r) : lookup i = some r := by
  rw [lookup,cond_eq_ite]
  split
  · exact e
  next no =>
    have h : 1000000 ≤ i := by
      unfold Nat.blt at no
      exact le_of_not_gt (fun m => no (Nat.ble_eq_true_of_le m))
    unfold Sharp.look at e
    rw [far blocks _ _ rfl (by omega)] at e
    simp [nth] at e

theorem combined (checked : extra.all (validAll lookup) = true) : Safe lookup := by
  intro i r e
  rw [lookup,cond_eq_ite] at e
  split at e
  · exact transport extendsOld le_rfl (Sharp.sound e)
  · exact nth_valid (Blocks.get_all rfl checked _ _) e

theorem gates : Gates lookup := by
  intro side v hv
  cases side <;> rcases hv with rfl|rfl
  · exact ⟨1000001,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨1000003,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨1000000,_,rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨1000002,_,rfl,by decide +kernel,by decide +kernel⟩

def lowAll (l : List Row) := l.all checkLow

theorem baseLow : blocks.all lowAll = true := by decide +kernel
theorem extraLow : extra.all lowAll = true := by decide +kernel

theorem safeBudget {i : ℕ} {r : Row} (e : lookup i = some r) : checkLow r = true := by
  have aux {l : List Row} {j : ℕ} (k : lowAll l = true) (h : nth l j = some r) : checkLow r = true := by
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
  · exact aux (Blocks.get_all rfl baseLow _ _) e
  · exact aux (Blocks.get_all rfl extraLow _ _) e

theorem verifiedOf (checked : extra.all (validAll lookup) = true) : Verified lookup :=
  ⟨combined checked,gates,safeBudget⟩

end WordAnt.Discount
