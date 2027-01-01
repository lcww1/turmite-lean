import Escape.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The cell (x,b) is the only switch between the two fields. -/
def paintAt (a b : ℤ) (s : Rotor) : Tiles := fun c =>
  if c=(a+b+1,b) then s
  else if (c.2=0 ∧ 0<c.1 ∧ c.1 ≤ a) ∨
      (0 ≤ c.2 ∧ c.2 < b ∧ (c.1-c.2=a+1 ∨ c.1+c.2=a+2*b))
    then .left else .right

def block (x b : ℤ) : Mask :=
  {((x,b),.right),((x,b+1),.right),((x+1,b+1),.right),((x+1,b),.right)}

theorem mem_block (x b : ℤ) (d : Cell × Rotor) :
    d ∈ block x b ↔ d = ((x,b),.right) ∨ d = ((x,b+1),.right) ∨
      d = ((x+1,b+1),.right) ∨ d = ((x+1,b),.right) := by simp [block]

theorem block_four (x b : ℤ) : (block x b).card = 4 := by
  simp [block, Finset.card_insert_of_notMem]

/-- After the summit the common descent follows x+y=a+2b on south arrivals. -/
theorem down (a b : ℤ) (k : ℕ) (x : ℤ) (_B : 0 < b)
    (le : (k : ℤ) ≤ b) (eq : x+(k:ℤ)-1=a+2*b) :
    Duo (paintAt a b .left) (paintAt a b .right) ((x,(k:ℤ)-1),.south) ∅ (2*k) 0 := by
  induction k generalizing x with
  | zero =>
    refine ⟨∅,?_,?_⟩
    · exact ⟨∅,by simp [fits],by simp,fun _ _ => .stop (by simp)⟩
    · rw [show (∅ : Mask) ∆ ∅ = ∅ by ext; simp]
      exact stopB _ (by simp)
  | succ k ih =>
    rw [show (↑(k+1):ℤ)-1=k by omega,show 2*(k+1)=2*k+1+1 by omega]
    have e (s : Rotor) : paintAt a b s (x,k) = .left := by
      simp only [paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    have f (s : Rotor) : paintAt a b s (x+1,k) = .right := by
      simp only [paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
    refine bothB (q := ((x+1,k),.east)) ?_ (by simp) ((e _).trans (e _).symm) ?_
    · simp [next,e,Parity.turn,Parity.turnLeft,neighbour]
    refine bothB ?_ (by simp) ((f _).trans (f _).symm) (ih (x+1) (by omega) (by omega))
    simp [next,f,Parity.turn,Parity.turnRight,neighbour]

theorem summit (a : ℤ) (b : ℕ) (B : 0 < b) :
    Duo (paintAt a b .left) (paintAt a b .right) ((a+b+1,b),.east)
      (block (a+b+1) b) (2*b+1) := by
  let x : ℤ := a+b+1
  let f := paintAt a b .left
  let g := paintAt a b .right
  have c0 : f (x,b) = .left := by simp [f,x,paintAt]
  have c1 : f (x,(b:ℤ)+1) = .right := by
    simp only [f,x,paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
  have c2 : f (x+1,(b:ℤ)+1) = .right := by
    simp only [f,x,paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
  have c3 : f (x+1,b) = .right := by
    simp only [f,x,paintAt,Prod.mk.injEq];split_ifs <;> first | rfl | omega
  have c4 : g (x,b) = .right := by simp [g,x,paintAt]
  let u : Position := ((x,b),.east)
  have t0 : next f u = ((x,(b:ℤ)+1),.north) := by simp [u,next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t1 : next f ((x,(b:ℤ)+1),.north) = ((x+1,(b:ℤ)+1),.east) := by simp [next,c1,Parity.turn,Parity.turnRight,neighbour]
  have t2 : next f ((x+1,(b:ℤ)+1),.east) = ((x+1,(b:ℤ)),.south) := by simp [next,c2,Parity.turn,Parity.turnRight,neighbour]
  have t3 : next f ((x+1,b),.south) = ((x,(b:ℤ)),.west) := by simp [next,c3,Parity.turn,Parity.turnRight,neighbour]
  have t4 : next f ((x,b),.west) = ((x,(b:ℤ)-1),.south) := by simp [next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t5 : next g u = ((x,(b:ℤ)-1),.south) := by simp [u,next,c4,Parity.turn,Parity.turnRight,neighbour]
  obtain ⟨z,A,D⟩ := down a b b x (by omega) le_rfl (by unfold x;omega)
  rw [show z ∆ ∅ = z by ext;simp [Finset.mem_symmDiff]] at D
  rw [Nat.zero_add] at A
  -- The common tail has the same explicit certificate in both fields.
  have a1 := pushB t4 (by simp) A
  have a2 := pushB t3 (by simp) a1
  have a3 := pushB t2 (by simp;omega) a2
  have a4 := pushB t1 (by simp;omega) a3
  have a5 := pushB t0 (by simp [u]) a4
  unfold Duo
  rw [show 4+(2*b+1)=2*b+5 by omega]
  refine ⟨_,a5,?_⟩
  have b' := pushB t5 (by simp [u]) D
  convert b' using 1
  ext ⟨p,r⟩
  simp only [u,c0,c1,c2,c3,c4,mem_block,Finset.mem_symmDiff,Finset.mem_singleton,
    ← show x = a+(b:ℤ)+1 from rfl]
  grind

end
end TurmiteLean.Redraw.Probability.Escape
