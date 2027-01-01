import Escape.Peak
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem climb (a b k : ℕ) (B : 2 ≤ b) (le : k ≤ b) :
    Duo (paintAt a b .left) (paintAt a b .right) (((a:ℤ)+k+1,k),.east)
      (block ((a:ℤ)+b+1) b) (2*b+1+2*(b-k)) := by
  induction le using Nat.decreasingInduction with
  | self => simpa using summit a b (by omega)
  | of_succ k h ih =>
    let x : ℤ := (a:ℤ)+k+1
    have e (s : Rotor) : paintAt a b s (x,k) = .left := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    have f (s : Rotor) : paintAt a b s (x,(k:ℤ)+1) = .right := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    rw [show 2*b+1+2*(b-k)=2*b+1+2*(b-(k+1))+1+1 by omega]
    refine bothB (q := ((x,(k:ℤ)+1),.north)) ?_ (by simp) ((e _).trans (e _).symm) ?_
    · change next _ ((x,k),.east) = _
      simp [next,e,Parity.turn,Parity.turnLeft,neighbour]
    refine bothB ?_ (by simp;omega) ((f _).trans (f _).symm) ih
    simp [next,f,Parity.turn,Parity.turnRight,neighbour]
    unfold x;omega

theorem road (m b k : ℕ) (B : 2 ≤ b) (le : k ≤ m) :
    Duo (paintAt (2*m) b .left) (paintAt (2*m) b .right) ((2*(k:ℤ)+1,0),.east)
      (block (2*m+b+1) b) (4*b+1+4*(m-k)) := by
  induction le using Nat.decreasingInduction with
  | self =>
    have a := climb (2*m) b 0 B (by omega)
    simpa [show 4*b+1=2*b+1+2*b by omega] using a
  | of_succ k h ih =>
    let x : ℤ := 2*(k:ℤ)+1
    have e (s : Rotor) : paintAt (2*m) b s (x,0) = .left := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | grind
    have f (s : Rotor) : paintAt (2*m) b s (x,1) = .right := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    have g (s : Rotor) : paintAt (2*m) b s (x+1,1) = .right := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    have j (s : Rotor) : paintAt (2*m) b s (x+1,0) = .left := by
      simp only [paintAt,x,Prod.mk.injEq];split_ifs <;> first | rfl | grind
    rw [show 4*b+1+4*(m-k)=4*b+1+4*(m-(k+1))+1+1+1+1 by omega]
    refine bothB (q := ((x,1),.north)) ?_ (by simp) ((e _).trans (e _).symm) ?_
    · change next _ ((x,0),.east) = _
      simp [next,e,Parity.turn,Parity.turnLeft,neighbour]
    refine bothB (q := ((x+1,1),.east)) ?_ (by simp) ((f _).trans (f _).symm) ?_
    · simp [next,f,Parity.turn,Parity.turnRight,neighbour]
    refine bothB (q := ((x+1,0),.south)) ?_ (by simp) ((g _).trans (g _).symm) ?_
    · simp [next,g,Parity.turn,Parity.turnRight,neighbour]
    refine bothB ?_ (by simp) ((j _).trans (j _).symm) ih
    simp [next,j,Parity.turn,Parity.turnLeft,neighbour]
    unfold x;omega

def digit (n t : ℕ) := block (4*(n:ℤ)+(2*t+2)+1) (2*t+2)

theorem from_start (n t : ℕ) :
    Duo (paintAt (4*n) (2*t+2) .left) (paintAt (4*n) (2*t+2) .right) home
      (digit n t) (8*n+8*t+10) := by
  have e (s : Rotor) : paintAt (4*n) (2*t+2) s (0,0) = .right := by
    simp only [paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
  have h := road (2*n) (2*t+2) 0 (by omega) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,mul_zero,zero_add,
    Nat.sub_zero,show 2*((2:ℤ)*n)=4*n by ring,show 4*(2*t+2)+1+4*(2*n)=8*n+8*t+9 by omega] at h
  refine bothB ?_ (by simp [home]) ((e _).trans (e _).symm) h
  simp [next,e,home,Parity.turn,Parity.turnRight,neighbour]

end
end TurmiteLean.Redraw.Probability.Escape
