import Generated
namespace Sweeper.Memory.Affine
def caps (q : Nat) : Table := if q=0 then caps0 else if q=1 then caps1 else caps2

def longest (q n j : Nat) :=
  if q=0 then 72*n+2780
  else if q=2 then 72*n+2852
  else if j<24*n+764 then 72*n+2708
  else if j<24*n+779 then 72*n+2684
  else if j<24*n+882 then 48*n+1996
  else if j<24*n+910 then 48*n+1836
  else if j<24*n+946 then 48*n+1908
  else 72*n+2924

theorem piecewise {q n j : Nat} (hq : q<3) (hn : 60 ≤ n) (hj : j < clockQ q n)
    {P : Nat → Prop} (r : Models (caps q) n j P) : Peak P (longest q n j) := by
  have put {x y : Nat} (a : Peak P x) (z : x=y) : Peak P y := z ▸ a
  have ge : (60:Int) ≤ n := by omega
  have alt : q=0 ∨ q=2 ∨ q=1 := by omega
  rcases alt with rfl|rfl|rfl <;> simp only [clockQ] at hj
  · have a := exactPeak seg0_0 ge (j:=j) (by simp only [active,Line.eval];omega) r
    unfold longest
    exact put a (by simp [Line.eval] <;> omega)
  · have a := exactPeak seg2_0 ge (j:=j) (by simp only [active,Line.eval];omega) r
    unfold longest
    exact put a (by simp [Line.eval] <;> omega)
  · simp only [longest, show ¬(1:Nat)=0 by decide,show ¬(1:Nat)=2 by decide,ite_false]
    split
    · have a := exactPeak seg1_0 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)
    split
    · have a := exactPeak seg1_1 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)
    split
    · have a := exactPeak seg1_2 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)
    split
    · have a := exactPeak seg1_3 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)
    split
    · have a := exactPeak seg1_4 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)
    · have a := exactPeak seg1_5 ge (j:=j) (by simp only [active,Line.eval];omega) r
      exact put a (by simp [Line.eval] <;> omega)

def CapReduction (n j : Nat) := Models (caps (n%3)) n j
  (fun g => ∃ d b, Link prepared (S n+j) d b ∧ d+b=g)

theorem blankGap (e : Entry) (p : Prefix) (n j : Nat) (hn : 60 ≤ n)
    (hj : j < clockQ (n%3) n) (r : CapReduction n j) :
    MaxGap real (D+(S n+j)) (longest (n%3) n j) := by
  have h := seedMono (i:=2) (j:=n) (by omega)
  have z : S 2 = 2064 := by decide +kernel
  rw [(sameMeasures e p (S n+j) (by omega)).2.2]
  exact piecewise (by omega) hn hj r

end Sweeper.Memory.Affine
#print axioms Sweeper.Memory.Affine.blankGap
