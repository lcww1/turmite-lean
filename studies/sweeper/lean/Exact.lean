import Ledger
import Recover0
import Recover1
import Recover2
import Piecewise
import Entrance
namespace Sweeper.Memory.Affine.Census

theorem seg0_0 : verifies [long0] ⟨⟨0,0⟩,⟨24,958⟩⟩ ⟨72,2780⟩ := by decide +kernel
theorem seg1_0 : verifies [long1] ⟨⟨0,0⟩,⟨24,764⟩⟩ ⟨72,2708⟩ := by decide +kernel
theorem seg1_1 : verifies [long1] ⟨⟨24,764⟩,⟨24,779⟩⟩ ⟨72,2684⟩ := by decide +kernel
theorem seg1_2 : verifies [long1] ⟨⟨24,779⟩,⟨24,882⟩⟩ ⟨48,1996⟩ := by decide +kernel
theorem seg1_3 : verifies [long1] ⟨⟨24,882⟩,⟨24,910⟩⟩ ⟨48,1836⟩ := by decide +kernel
theorem seg1_4 : verifies [long1] ⟨⟨24,910⟩,⟨24,946⟩⟩ ⟨48,1908⟩ := by decide +kernel
theorem seg1_5 : verifies [long1] ⟨⟨24,946⟩,⟨24,1082⟩⟩ ⟨72,2924⟩ := by decide +kernel
theorem seg2_0 : verifies [long2] ⟨⟨0,0⟩,⟨24,922⟩⟩ ⟨72,2852⟩ := by decide +kernel

theorem piecewise {q n j : Nat} (hq : q<3) (hn : 60 ≤ n) (hj : j < clockQ q n)
    {P : Nat → Prop} (r : Models [recovered q] n j P) : Peak P (longest q n j) := by
  have put {x y : Nat} (a : Peak P x) (z : x=y) : Peak P y := z ▸ a
  have ge : (60:Int) ≤ n := by omega
  have alt : q=0 ∨ q=2 ∨ q=1 := by omega
  rcases alt with rfl|rfl|rfl <;> simp only [clockQ] at hj
  · rw [fromWalk0] at r
    have a := exactPeak seg0_0 ge (j:=j) (by simp only [active,Line.eval];omega) r
    unfold longest
    exact put a (by simp [Line.eval] <;> omega)
  · rw [fromWalk2] at r
    have a := exactPeak seg2_0 ge (j:=j) (by simp only [active,Line.eval];omega) r
    unfold longest
    exact put a (by simp [Line.eval] <;> omega)
  · rw [fromWalk1] at r
    simp only [longest, show ¬(1:Nat)=0 by decide,show ¬(1:Nat)=2 by decide,ite_false]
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


theorem preparedGap {n j : Nat} (hn : 60 ≤ n) (hj : j < clockQ (n%3) n) :
    MaxGap prepared (S n+j) (longest (n%3) n j) :=
  piecewise (by omega) hn hj (captures hn hj)

theorem blankGapWithPrefix (e : Entry) (p : Prefix) {n j : Nat} (hn : 60 ≤ n)
    (hj : j < clockQ (n%3) n) :
    MaxGap real (D+(S n+j)) (longest (n%3) n j) := by
  have h := seedMono (i:=2) (j:=n) (by omega)
  have z : S 2 = 2064 := by decide +kernel
  rw [(sameMeasures e p (S n+j) (by omega)).2.2]
  exact preparedGap hn hj

theorem clock124 : S 124=I+63610 := by
  have h : S 122=2064+tsum 2 2 (3*40) := by
    rw [S,show 122=120+1+1 by rfl,tsum,tsum,←Nat.add_assoc]
    congr 1
  rw [clock_triples] at h
  rw [show 124=122+1+1 by rfl,Sstep,Sstep,h]
  decide +kernel

theorem blankGap (e : Entry) {n j : Nat} (hn : 124 ≤ n)
    (hj : j < clockQ (n%3) n) :
    MaxGap real (D+(S n+j)) (longest (n%3) n j) := by
  have r := seedMono hn
  rw [clock124] at r
  let t:=S n+j-I
  have k : I+t=S n+j := by unfold t; omega
  have u : E+t=D+(S n+j) := by have : E=D+I:=rfl;omega
  have v (d p : Nat) := matchLink e t d p (by omega)
  rw [←u]
  have m:=preparedGap (show 60≤n by omega) hj
  rw [←k] at m
  simpa only [MaxGap,Peak,v] using m
end Sweeper.Memory.Affine.Census
#print axioms Sweeper.Memory.Affine.Census.preparedGap
#print axioms Sweeper.Memory.Affine.Census.blankGapWithPrefix
#print axioms Sweeper.Memory.Affine.Census.blankGap
