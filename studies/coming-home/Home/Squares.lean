import Home.Kernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- Residual square with lower left corner (2n+1,0). -/
def patch4 (n : ℕ) : Finset Cell :=
  let x : ℤ := 2*(n:ℤ)+1
  {(x,0),(x,1),(x+1,1),(x+1,0)}

def square (n : ℕ) := pins (fun _ => .right) (patch4 n)

theorem sq_mem (n : ℕ) (d : Cell × Rotor) :
    d ∈ square n ↔ d.1 ∈ patch4 n ∧ d.2 = .right := by
  obtain ⟨c,r⟩ := d
  obtain ⟨i,j⟩ := c
  simp [square,pins,eq_comm]

theorem sq_ne (n : ℕ) : square n ≠ ∅ := by
  have h : (((2*(n:ℤ)+1,0),Rotor.right)) ∈ square n := by simp [sq_mem,patch4]
  exact Finset.ne_empty_of_mem h

theorem sq_inj : Function.Injective square := by
  intro a b h
  have m : ((2*(a:ℤ)+1,0),Rotor.right) ∈ square b := by rw [← h];simp [sq_mem,patch4]
  simp [sq_mem,patch4] at m
  omega

theorem sq_mass (v : Word) (n : ℕ) :
    weight v (square n) = (mass v {Rotor.right})^4 := by
  unfold square
  rw [product_weight v (own (fun _ => Rotor.right) (patch4 n)),Finset.prod_const]
  have e : (square n).image Prod.fst = patch4 n := by
    ext ⟨i,j⟩; simp [sq_mem]
  rw [show (pins (fun _ => Rotor.right) (patch4 n)).image Prod.fst = patch4 n from e]
  have k : (patch4 n).card = 4 := by
    simp [patch4,Finset.card_insert_of_notMem]
  rw [k]

def Together (f g : Tiles) (p : Position) (d : Mask) :=
  ∃ z, Walk f p z ∧ Walk g p (z ∆ d)

theorem same_step {f g : Tiles} {p : Position} {d : Mask} (h : 0 ≤ p.1.2)
    (e : f p.1 = g p.1) (b : Together f g (next f p) d) : Together f g p d := by
  obtain ⟨z,u,w⟩ := b
  refine ⟨_,Walk.step h u,?_⟩
  have E : next f p = next g p := by simp [next,e]
  rw [E] at w
  rw [symmDiff_right_comm,e]
  exact .step h w

def plan (n : ℕ) (a : Rotor) : Tiles := fun c =>
  if c = (2*(n:ℤ)+1,0) then a
  else if c.2 = 0 ∧ 0 < c.1 ∧ c.1 ≤ 2*(n:ℤ) then .left else .right

theorem short_fits (n : ℕ) : plan n .right ∈ fits (square n) := by
  intro d h
  obtain ⟨c,r⟩ := d
  simp [sq_mem,patch4] at h
  rcases h with ⟨h,rfl⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [plan]

theorem prepend {f : Tiles} {p q : Position} {z : Mask}
    (e : next f p = q) (h : 0 ≤ p.1.2) (a : Walk f q z) :
    Walk f p (z ∆ {(p.1,f p.1)}) := .step h (e.symm ▸ a)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem loop_end (n : ℕ) :
    Together (plan n .left) (plan n .right) ((2*(n:ℤ)+1,0),.east) (square n) := by
  let x : ℤ := 2*(n:ℤ)+1
  let f := plan n .left
  have c0 : f (x,0) = .left := by simp [f,x,plan]
  have c1 : f (x,1) = .right := by simp [f,x,plan]
  have c2 : f (x+1,1) = .right := by simp [f,x,plan]
  have c3 : f (x+1,0) = .right := by simp [f,x,plan]
  have c4 : plan n .right (x,0) = .right := by simp [x,plan]
  let u : Position := ((x,0),.east)
  have t0 : next f u = ((x,1),.north) := by simp [u,next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t1 : next f ((x,1),.north) = ((x+1,1),.east) := by simp [next,c1,Parity.turn,Parity.turnRight,neighbour]
  have t2 : next f ((x+1,1),.east) = ((x+1,0),.south) := by simp [next,c2,Parity.turn,Parity.turnRight,neighbour]
  have t3 : next f ((x+1,0),.south) = ((x,0),.west) := by simp [next,c3,Parity.turn,Parity.turnRight,neighbour]
  have t4 : next f ((x,0),.west) = ((x,-1),.south) := by simp [next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t5 : next (plan n .right) u = ((x,-1),.south) := by simp [u,next,c4,Parity.turn,Parity.turnRight,neighbour]
  have a := prepend t4 (by simp) (Walk.stop (by simp))
  have b := prepend t3 (by simp) a
  have c := prepend t2 (by simp) b
  have d := prepend t1 (by simp) c
  refine ⟨_,prepend t0 (by simp) d,?_⟩
  have b' := prepend t5 (by simp [u]) (Walk.stop (by simp))
  convert b' using 1
  ext ⟨p,r⟩
  simp [u,c0,c1,c2,c3,c4,sq_mem,patch4,Finset.mem_symmDiff,← show x = 2*(n:ℤ)+1 from rfl]
  grind

/-- Work from the target back to the first eastbound entry. -/
theorem corridor (n k : ℕ) (le : k ≤ n) :
    Together (plan n .left) (plan n .right) ((2*(k:ℤ)+1,0),.east) (square n) := by
  induction le using Nat.decreasingInduction with
  | self => exact loop_end n
  | of_succ k h ih =>
    let x : ℤ := 2*(k:ℤ)+1
    let f := plan n .left
    let g := plan n .right
    have h0 (a : Rotor) : plan n a (x,0) = .left := by
      have ne : (x,(0:ℤ)) ≠ (2*(n:ℤ)+1,0) := by intro e; have := congrArg Prod.fst e; dsimp [x] at this; omega
      have ok : (0:ℤ) = 0 ∧ 0 < x ∧ x ≤ 2*(n:ℤ) := by unfold x; omega
      unfold plan
      rw [ite_eq_right ne, ite_eq_left ok]
    have h1 (a : Rotor) : plan n a (x,1) = .right := by simp [plan]
    have h2 (a : Rotor) : plan n a (x+1,1) = .right := by simp [plan]
    have h3 (a : Rotor) : plan n a (x+1,0) = .left := by
      have ne : (x+1,(0:ℤ)) ≠ (2*(n:ℤ)+1,0) := by intro e; have := congrArg Prod.fst e; dsimp [x] at this; omega
      have ok : (0:ℤ) = 0 ∧ 0 < x+1 ∧ x+1 ≤ 2*(n:ℤ) := by unfold x; omega
      unfold plan
      rw [ite_eq_right ne, ite_eq_left ok]
    change Together f g ((x,0),.east) _
    apply same_step (by simp) ((h0 .left).trans (h0 .right).symm)
    simp only [f,next,h0,Parity.turn,Parity.turnLeft,neighbour,Int.zero_add]
    apply same_step (by simp) ((h1 .left).trans (h1 .right).symm)
    simp only [next,h1,Parity.turn,Parity.turnRight,neighbour]
    apply same_step (by simp) ((h2 .left).trans (h2 .right).symm)
    simp only [next,h2,Parity.turn,Parity.turnRight,neighbour,sub_self]
    apply same_step (by simp) ((h3 .left).trans (h3 .right).symm)
    simp only [next,h3,Parity.turn,Parity.turnLeft,neighbour]
    rw [show x+1+1=2*((↑(k+1):ℤ))+1 by unfold x;omega]
    exact ih

theorem from_home (n : ℕ) :
    Together (plan n .left) (plan n .right) home (square n) := by
  have e (a : Rotor) : plan n a (0,0) = .right := by
    simp [plan];omega
  apply same_step (by simp [home]) ((e .left).trans (e .right).symm)
  simpa [home,next,e,Parity.turn,Parity.turnRight,neighbour] using corridor n 0 (Nat.zero_le _)

theorem two_laps {v : Word} (V : Both v) (n : ℕ) :
    ∃ x : Mask, kernel v ∅ x ≠ 0 ∧ kernel v x (square n) ≠ 0 := by
  obtain ⟨x,a,b⟩ := from_home n
  have g : plan n .right ∈ fits x := by
    intro c hc
    by_cases h : c ∈ square n
    · exact short_fits n c h
    · exact b.agree c (Finset.mem_symmDiff.mpr (.inl ⟨hc,h⟩))
  exact ⟨x,possible V (f := plan n .left) (by simp [fits]) (by rw [show (∅ : Mask) ∆ x = x by ext; simp [Finset.mem_symmDiff]]; exact a),
    possible V g b⟩

end
end TurmiteLean.Redraw.Probability.Home
