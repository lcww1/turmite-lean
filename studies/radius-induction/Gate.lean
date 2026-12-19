import Parity

/-! An explicit potential on the diagonal graph of left faces. The
unbounded half-plane includes the two infinite rows of boundary edges.
We only ever use the resulting values modulo two. -/
namespace TurmiteLean.Highways.Radius
open Memory Short

def Balanced (b : Cell → Nat) :=
  ∀ x y : Int, 0 ≤ x → (x+y)%2=0 → square b (x,y) % 2 = 0

private def lineSum (a : Int → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lineSum a n + a n

private def line (a : Int → Nat) (y : Int) : Nat :=
  if y<0 then lineSum (fun i => a (-i)) (-y).toNat
  else lineSum (fun i => a (i+1)) y.toNat

private theorem line_step (a : Int → Nat) (y : Int) :
    (line a y + line a (y-1))%2 = a y%2 := by
  unfold line
  by_cases h : y≤0
  · rw [ite_eq_left (show y-1<0 by omega),
        show (-(y-1)).toNat=(-y).toNat+1 by omega,lineSum,
        show -(((-y).toNat : Nat) : Int)=y by omega]
    split
    · omega
    · subst_vars
      have u : y=0 := by omega
      subst y
      simp [lineSum]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show y.toNat=(y-1).toNat+1 by omega,lineSum,
        show (((y-1).toNat : Nat) : Int)+1=y by omega]
    omega

/-- Index k denotes the column of left faces at lower-left x = k−1. -/
def potential (b : Cell → Nat) : Nat → Int → Nat
  | 0,y => line (fun i => b (0,i)) y
  | k+1,y => potential b k (y-1) + b (k,y)

private theorem vertical {b : Cell → Nat} (even : Balanced b) (k : Nat) (y : Int)
    (hy : ((k:Int)+y)%2=1) :
    (potential b k (y-1) + potential b k (y+1))%2 =
      (b (k,y) + b (k,y+1))%2 := by
  induction k generalizing y with
  | zero =>
    have u := line_step (fun i => b (0,i)) y
    have v := line_step (fun i => b (0,i)) (y+1)
    simp only [Int.add_sub_cancel] at v
    simp only [potential, Int.natCast_zero]
    omega
  | succ k ih =>
    have u := ih (y-1) (by omega)
    have v := even k y (by omega) (by omega)
    simp only [square,Int.sub_add_cancel] at u v
    simp only [potential,Int.add_sub_cancel,Int.natCast_succ]
    omega

/-- Gate (x,y) connects (x−1,y) to (x,y−1) at even parity,
and (x−1,y−1) to (x,y) at odd parity. -/
def edgeValue (P : Nat → Int → Nat) (x : Nat) (y : Int) : Nat :=
  if ((x:Int)+y)%2=0 then (P x y + P (x+1) (y-1))%2
  else (P x (y-1) + P (x+1) y)%2

theorem edge_potential {b : Cell → Nat} (even : Balanced b) (x : Nat) (y : Int) :
    edgeValue (potential b) x y = b (x,y)%2 := by
  unfold edgeValue
  split
  next h =>
    have v := vertical even x (y-1) (by omega)
    simp only [Int.sub_add_cancel] at v
    rw [potential]
    omega
  next =>
    rw [potential]
    omega

end TurmiteLean.Highways.Radius
