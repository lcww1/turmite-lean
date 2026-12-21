import Seams
import ReplayA0
import ReplayD0
import ReplayB0
import ReplayU0
import ReplayC0
import ReplayA1
import ReplayD1
import ReplayB1
import ReplayU1
import ReplayC1
import ReplayA2
import ReplayD2
import ReplayB2
import ReplayU2
import ReplayC2
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def listA : Nat → List Slot
  | 0 => positionsA0
  | 1 => positionsA1
  | _ => positionsA2
def listD : Nat → List Slot
  | 0 => positionsD0
  | 1 => positionsD1
  | _ => positionsD2
def listB : Nat → List Slot
  | 0 => positionsB0
  | 1 => positionsB1
  | _ => positionsB2
def listU : Nat → List Slot
  | 0 => positionsU0
  | 1 => positionsU1
  | _ => positionsU2
def listC : Nat → List Slot
  | 0 => positionsC0
  | 1 => positionsC1
  | _ => positionsC2
def fresh (q : Nat) : Table := [listA q,listD q,listB q,listU q,listC q]

theorem proofA (q : Nat) (hq : q<3) : verify (aSpec) (firstWord q) (northA q) (northB q ++ rowP 18) (listA q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact okA0
  · exact okA1
  · exact okA2

theorem zoneA (q : Nat) (hq : q<3) (s : Slot) (m : s∈listA q) : s.zone=top := by
  have h : (listA q).all (fun a => decide (a.zone=top)) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)

theorem proofD (q : Nat) (hq : q<3) : verify (dSpec (northB q).length (northP q)) (dropTile) (downPre) (downPost) (listD q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact okD0
  · exact okD1
  · exact okD2

theorem zoneD (q : Nat) (hq : q<3) (s : Slot) (m : s∈listD q) : s.zone=mid := by
  have h : (listD q).all (fun a => decide (a.zone=mid)) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)

theorem proofB (q : Nat) (hq : q<3) : verify (bSpec (northB q).length (northP q)) (floorWord q) (rowP (-18) ++ southA) (southB) (listB q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact okB0
  · exact okB1
  · exact okB2

theorem zoneB (q : Nat) (hq : q<3) (s : Slot) (m : s∈listB q) : s.zone=bottom := by
  have h : (listB q).all (fun a => decide (a.zone=bottom)) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)

theorem proofU (q : Nat) (hq : q<3) : verify (uSpec (northB q).length (northP q)) (riseTile) (upPre) (upPost) (listU q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact okU0
  · exact okU1
  · exact okU2

theorem zoneU (q : Nat) (hq : q<3) (s : Slot) (m : s∈listU q) : s.zone=mid := by
  have h : (listU q).all (fun a => decide (a.zone=mid)) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)

theorem proofC (q : Nat) (hq : q<3) : verify (cSpec) (lastWord q) (northB q) (northC q) (listC q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact okC0
  · exact okC1
  · exact okC2

theorem zoneC (q : Nat) (hq : q<3) (s : Slot) (m : s∈listC q) : s.zone=top := by
  have h : (listC q).all (fun a => decide (a.zone=top)) := by
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s m)

theorem certified (q : Nat) (hq : q<3) : cert (fresh q) (constants q) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

end Sweeper.Memory.Back
