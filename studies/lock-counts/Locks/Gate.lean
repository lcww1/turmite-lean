import Locks.Bits
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {v : Word}
def tip (n : ℕ) : Cell := (2*(n:ℤ)+1,0)
def bend (n : ℕ) (r : Tiles) : Tiles := fun c => if c = tip n then .left else r c

theorem detour (n : ℕ) (r : Tiles) (R : r ∈ fits (square n)) :
    Together (bend n r) r (tip n,.east) (square n) := by
  let x : ℤ := 2*(n:ℤ)+1
  have B (c : Cell) (h : c ∈ patch4 n) : r c = .right := R (c,.right) ((sq_mem _ _).mpr ⟨h,rfl⟩)
  have b0 : r (x,0) = .right := B _ (by simp [patch4,x])
  have b1 : r (x,1) = .right := B _ (by simp [patch4,x])
  have b2 : r (x+1,1) = .right := B _ (by simp [patch4,x])
  have b3 : r (x+1,0) = .right := B _ (by simp [patch4,x])
  let f := bend n r
  have c0 : f (x,0) = .left := by simp [f,bend,← show (x,(0:ℤ)) = tip n from rfl]
  have c1 : f (x,1) = .right := by simp [f,bend,← show (x,(0:ℤ)) = tip n from rfl,b1]
  have c2 : f (x+1,1) = .right := by simp [f,bend,← show (x,(0:ℤ)) = tip n from rfl,b2]
  have c3 : f (x+1,0) = .right := by simp [f,bend,← show (x,(0:ℤ)) = tip n from rfl,b3]
  have c4 : r (x,0) = .right := b0
  let u : Position := ((x,0),.east)
  have t0 : next f u = ((x,1),.north) := by simp [u,next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t1 : next f ((x,1),.north) = ((x+1,1),.east) := by simp [next,c1,Parity.turn,Parity.turnRight,neighbour]
  have t2 : next f ((x+1,1),.east) = ((x+1,0),.south) := by simp [next,c2,Parity.turn,Parity.turnRight,neighbour]
  have t3 : next f ((x+1,0),.south) = ((x,0),.west) := by simp [next,c3,Parity.turn,Parity.turnRight,neighbour]
  have t4 : next f ((x,0),.west) = ((x,-1),.south) := by simp [next,c0,Parity.turn,Parity.turnLeft,neighbour]
  have t5 : next (r) u = ((x,-1),.south) := by simp [u,next,c4,Parity.turn,Parity.turnRight,neighbour]
  have a := prepend t4 (by simp) (Walk.stop (by simp))
  have b := prepend t3 (by simp) a
  have c := prepend t2 (by simp) b
  have d := prepend t1 (by simp) c
  change Together f r u _
  refine ⟨_,prepend t0 (by simp [u]) d,?_⟩
  have b' := prepend t5 (by simp [u]) (Walk.stop (by simp))
  convert b' using 1
  ext ⟨p,t⟩
  simp [u,c0,c1,c2,c3,c4,sq_mem,patch4,Finset.mem_symmDiff,← show x = 2*(n:ℤ)+1 from rfl]
  grind


theorem around (n : ℕ) (r : Tiles) (R : r ∈ fits (square n)) (z)
    (w : Walk r (tip n,.west) z) : False := by
  let x := 2*(n:ℤ)+1
  have B (c : Cell) (h : c ∈ patch4 n) : r c = .right := R (c,.right) ((sq_mem _ _).mpr ⟨h,rfl⟩)
  have b0 : r (x,0) = .right := B _ (by simp [patch4,x])
  have b1 : r (x,1) = .right := B _ (by simp [patch4,x])
  have b2 : r (x+1,1) = .right := B _ (by simp [patch4,x])
  have b3 : r (x+1,0) = .right := B _ (by simp [patch4,x])
  have t0 : next r ((x,0),.west) = ((x,1),.north) := by simp [next,b0,Parity.turn,Parity.turnRight,neighbour]
  have t1 : next r ((x,1),.north) = ((x+1,1),.east) := by simp [next,b1,Parity.turn,Parity.turnRight,neighbour]
  have t2 : next r ((x+1,1),.east) = ((x+1,0),.south) := by simp [next,b2,Parity.turn,Parity.turnRight,neighbour]
  have t3 : next r ((x+1,0),.south) = ((x,0),.west) := by simp [next,b3,Parity.turn,Parity.turnRight,neighbour]
  change Walk r ((x,0),.west) z at w
  have e := w.unique (prepend t0 (by simp) (prepend t1 (by simp) (prepend t2 (by simp) (prepend t3 (by simp) w))))
  have a := Finset.ext_iff.mp e ((x,0),.right)
  simp [Finset.mem_symmDiff,b0] at a

theorem turnAside (n : ℕ) (r : Tiles) (R : r ∈ fits (square n)) {p z}
    (w : Walk r p z) (hp : Proper p) (e : (tip n,.right) ∈ z) :
    Together (bend n r) r p (square n) := by
  induction w with
  | stop => simp at e
  | @step p z h w ih =>
    by_cases d : p.1 = tip n
    · obtain ⟨c,s⟩ := p
      change c = tip n at d
      subst c
      have a := Walk.step h w
      cases s
      · simp [Proper,tip] at hp
      · exact detour n r R
      · simp [Proper,tip] at hp
      · exact (around n r R _ a).elim
    have m : bend n r p.1 = r p.1 := ite_eq_right d
    apply same_step h m
    rw [show next (bend n r) p = next r p by simp [next,m]]
    apply ih (proper_next _ hp)
    have ne : tip n ≠ p.1 := Ne.symm d
    simpa [Finset.mem_symmDiff,ne] using e

theorem tip_used (n : ℕ) {z} (h : Walk (Home.plan n .right) home z) : (tip n,.right) ∈ z := by
  obtain ⟨m,a,b⟩ := from_home n
  rw [h.unique b]
  refine Finset.mem_symmDiff.mpr (.inr ⟨(sq_mem _ _).mpr ⟨by simp [tip,patch4],rfl⟩,?_⟩)
  intro i
  have e : Home.plan n .left (tip n) = .right := a.agree _ i
  simp [Home.plan,tip] at e

end
end TurmiteLean.Redraw.Probability.Locks
