import PairsOnWall
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace TurmiteLean.Highways.West.Repair
open Memory Short Finset

/-! Each counted odd read is indexed by its row AND turn. A left read
is assigned to the even row above, a right read to the row below. -/
noncomputable def counted (v : Int → Nat) :=
  evenReads v + ∑ i ∈ range 30,
    (hits (profile (2*(i:Int)-24-1)) .left (v (2*(i:Int)-24-1)) +
     hits (profile (2*(i:Int)-24+1)) .right (v (2*(i:Int)-24+1)))

theorem partition (c n : Nat) : hits c .left n + hits c .right n = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [hits,hits]
    cases h : letter LRRLL ((c+i)%5) <;> simp <;> omega

theorem twice_even {v : Int → Nat} (h : balanced v) : counted v = evenReads v + evenReads v := by
  unfold counted
  apply congrArg (evenReads v + ·)
  unfold evenReads
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨p,q⟩ := h (2*(i:Int)-24) (by omega)
  rw [← p,← q,partition]

theorem strip_below {s : State} (w : Strip s (-54) 33 28) (y : Int)
    (l : -22 ≤ y) (u : y ≤ 31) : letter LRRLL (s.symbols (-53,y)) = .right := by
  let j := (32-y).toNat/2
  obtain ⟨x,z⟩ := (w.2 j (by dsimp [j];omega)).2
  have q : ((-53:Int),y) = ((-54:Int)+1,33-2*(j:Int)-1) ∨
      ((-53:Int),y) = ((-54:Int)+1,33-2*(j:Int)-2) := by
    simp only [Prod.mk.injEq]
    dsimp [j]
    omega
  rcases q with e|e
  · rw [e];exact x
  rw [e];exact z

theorem landing {a n : Nat} (s : Column blank a)
    (start : -53 < (point a).1)
    (safe : ∀ i ≤ n, -53 ≤ (point (a+i)).1)
    (pre : AtPose blank (a+n) (-53) 32 .west)
    (via : AtPose blank (a+n+1) (-53) 33 .north)
    (dest : AtPose (walk LRRLL blank (a+n+2)) 0 (-54) 33 .west)
    (target : Pairs (walk LRRLL blank (a+n+2)) 28) :
    94 ≤ evenReads (steps a n) ∧ 188 ≤ counted (steps a n) := by
  have h := physical s start safe pre.2
  have r : restores (steps a n) := by
    intro y l u
    have x := strip_below ((strip_iff_pairs dest).mpr target) y l u
    change letter LRRLL (ink LRRLL blank (a+n+2) (-53,y)) = .right at x
    rw [preserve via _ _ (by simp;omega),preserve pre _ _ (by simp;omega),shade s] at x
    exact x
  have c := floor94 h r
  rw [twice_even h]
  omega
#print axioms landing
end TurmiteLean.Highways.West.Repair
