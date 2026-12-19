import TurmiteLean.Highways.SquareAtlas.Orbit

/-! Rules with distinct blank transients can enter the same physical path.
The equality here uses the recorded entry times and the original coordinates. -/
namespace TurmiteLean.Highways.SquareAtlas
open SquareCircuit PrefixCertificate GrowingStrips

def later (early late : List Segment) (n : Nat) : List Event :=
  (List.range n).flatMap (fun i =>
    layer (early.map Segment.group) (i+1)++layer (late.map Segment.group) (i+1))

theorem unroll {c : Circuit} (v : Valid c) (n : Nat) :
    itinerary c.plan (n+1)=itinerary c.plan 1++later c.early c.late n := by
  induction n with
  | zero => simp [later]
  | succ n ih =>
    rw [itinerary_succ,ih,layer_succ v]
    simp [later,List.range_succ,List.append_assoc]

private theorem before_event {w : Word} {q stop : Pose} {e : Event} (xs ys : List Event)
    (h : Chain w q (xs++e::ys) stop) : Chain w q xs e.pose := by
  induction xs generalizing q with
  | nil => cases h; exact .nil _
  | cons a as' ih => cases h with | cons _ tail => exact .cons _ (ih tail)

theorem pose_at_split {c : Circuit} (v : Certified c) {n : Nat} {xs ys : List Event} {e : Event}
    (eqn : itinerary c.plan (n+1)=xs++e::ys) :
    (⟨(sample c.opening xs.length).cell,(sample c.opening xs.length).heading⟩ : Pose)=e.pose := by
  have ch := full_chain v.toValid n
  rw [eqn] at ch
  exact (replay_checkpoint v.ordered v.ledgers eqn (before_event xs ys ch)).1

private theorem indexed_pose {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    (k n : Nat) (hk : k<(later c.early c.late n).length) :
    (⟨(orbit w (c.entry+k)).cell,(orbit w (c.entry+k)).heading⟩ : Pose)=(later c.early c.late n)[k].pose := by
  let xs := later c.early c.late n
  let pre := itinerary c.plan 1++xs.take k
  have decomp : itinerary c.plan (n+1)=pre++xs[k]::xs.drop (k+1) := by
    rw [unroll v.toValid]
    change _=(_++xs.take k)++xs[k]::xs.drop (k+1)
    rw [List.append_assoc,← List.drop_eq_getElem_cons hk,List.take_append_drop]
  have hit := pose_at_split v decomp
  have initial := elapsed v.toValid 0
  have initLen : (itinerary c.plan 1).length=c.entry := by simpa [Circuit.northTime] using initial
  change k<xs.length at hk
  have len : pre.length=c.entry+k := by simp [pre,initLen,Nat.min_eq_left (Nat.le_of_lt hk)]
  rw [len] at hit
  rw [(state_law v a _).1,(state_law v a _).2.1]
  exact hit

theorem shared_path {c d : Circuit} (v : Certified c) (u : Certified d)
    (early : c.early=d.early) (late : c.late=d.late)
    {w r : Word} (a : Agrees c.opening w) (b : Agrees d.opening r) (k : Nat) :
    (orbit w (c.entry+k)).cell=(orbit r (d.entry+k)).cell ∧
    (orbit w (c.entry+k)).heading=(orbit r (d.entry+k)).heading := by
  let n := c.entry+k+1
  have eqn := congrArg List.length (unroll v.toValid n)
  rw [elapsed v.toValid,List.length_append] at eqn
  have initLen := elapsed v.toValid 0
  have ge := north_ge v.toValid n
  simp only [Circuit.northTime,Nat.mul_zero,Nat.add_zero] at initLen
  change (itinerary c.plan 1).length=c.entry at initLen
  rw [initLen] at eqn
  have hn : c.entry+k<n := by simp [n]
  have hk : k<(later c.early c.late n).length := by omega
  have hit := indexed_pose v a k n hk
  simp only [early,late] at hit hk
  have same := hit.trans (indexed_pose u b k n hk).symm
  exact ⟨congrArg Pose.cell same,congrArg Pose.dir same⟩

end TurmiteLean.Highways.SquareAtlas
