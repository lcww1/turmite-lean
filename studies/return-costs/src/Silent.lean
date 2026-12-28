import ByColour
import Drive
/-!
Price of hiding all side exits in the adjacent column. The balance law
is a necessary condition. A tail is listed from the inside to the outside.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TurmiteLean.Highways.Screen

def right (n : Nat) : Nat := 2*(n/5)+min 2 (n%5-2)
def left (n : Nat) : Nat := n - right n
def credit (n : Nat) : Nat :=
  if n%5 = 4 then 0 else if n%5 = 3 then 1 else 2*(n%5)
def low (m : Nat) := 2*m+3*(m%2)
def high (m : Nat) := 4*(m/3)+2*(m%3)

theorem lower_step (m k : Nat) (h : right (m+left k) = m) :
    low m ≤ credit k + credit (m+left k) + low (right k) := by
  generalize e : m+left k = j at *
  unfold left at e
  unfold low credit
  unfold right at *
  split_ifs <;> omega

theorem upper_step (m k : Nat) (h : left (m+right k) = m) :
    high m ≤ credit k + credit (m+right k) + high (left k) := by
  generalize e : m+right k = j at *
  unfold high credit
  unfold left at *
  unfold right at *
  split_ifs <;> omega

inductive Silent (outward inward : Nat → Nat) : Nat → Nat → Prop
| stop : Silent outward inward 0 0
| more {m k v : Nat} (h : outward (m+inward k) = m)
    (rest : Silent outward inward (outward k) v) :
    Silent outward inward m (credit k + credit (m+inward k) + v)

theorem low_bound {m v : Nat} (w : Silent right left m v) : low m ≤ v := by
  induction w with
  | stop => decide
  | @more m k v h _ ih => exact (lower_step m k h).trans (Nat.add_le_add_left ih _)
theorem high_bound {m v : Nat} (w : Silent left right m v) : high m ≤ v := by
  induction w with
  | stop => decide
  | @more m k v h _ ih => exact (upper_step m k h).trans (Nat.add_le_add_left ih _)

theorem bounds {m n u v : Nat} (a : Silent right left m u) (b : Silent left right n v) :
    6*m+4*n+9*(m%2)+2*(n%3) ≤ 3*(u+v) := by
  have := low_bound a
  have := high_bound b
  unfold low high at *
  omega
end TurmiteLean.Highways.Screen
