import TurmiteLean.Highways.SquareAtlas.SharedPath

/-! Membership in a later circuit is tested by inverting the existing
diagonal charts. Stage n of the double-lap clock uses itinerary layer n+1. -/
namespace TurmiteLean.Highways.SquareCaptures
open SquareCircuit SquareAtlas PrefixCertificate

def regular (c : Circuit) := (c.early++c.late).map Segment.group

def live (c : Circuit) (n : Nat) (z : Cell) : Bool :=
  (lanes (regular c)).any (fun a => (a.lookup (grid z)).any (fun m => decide ((n:Int)<m.key.stage)))

private theorem in_layer {c : Circuit} {i n : Nat} (hi : n≤i) {e : Event}
    (he : e∈layer (regular c) (i+1)) : live c n e.pose.cell=true := by
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have hit := lookup_event (g.lane a) (i+1) k (List.mem_range.mp hk)
  apply List.any_eq_true.mpr
  refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,?_⟩
  simp [hit.1,hit.2]; omega

private theorem containing_stage (f : Nat → Nat) (ge : ∀ j, j≤f j) {t n : Nat} (h : f n≤t) :
    ∃ i≥n, f i≤t ∧ t<f (i+1) := by
  have findStage (d j : Nat) (endBound : t≤j+d) (start : f j≤t) : ∃ i≥j, f i≤t ∧ t<f (i+1) := by
    induction d generalizing j with
    | zero => exact ⟨j,by omega,start,by have := ge (j+1); omega⟩
    | succ d ih =>
      by_cases last : t<f (j+1)
      · exact ⟨j,by omega,start,last⟩
      · obtain ⟨i,lo,hl,hh⟩ := ih (j+1) (by omega) (by omega)
        exact ⟨i,by omega,hl,hh⟩
  exact findStage t n (by omega) h

theorem future_live {c : Circuit} (v : Certified c) {n t : Nat} (ht : c.northTime n≤t) :
    live c n (sample c.opening t).cell=true := by
  obtain ⟨i,hi,lo,up⟩ := containing_stage _ (north_ge v.toValid) ht
  let xs := layer c.plan (i+1)
  let k := t-c.northTime i
  have len := elapsed v.toValid (i+1)
  rw [itinerary_succ,List.length_append,elapsed v.toValid] at len
  have hk : k<xs.length := by dsimp [k,xs]; omega
  have mem := List.getElem_mem hk
  have he : xs[k]∈layer (regular c) (i+1) := by
    change xs[k]∈layer c.plan (i+1) at mem
    rw [layer_succ v.toValid] at mem
    simpa [regular,layer] using mem
  have split : itinerary c.plan (i+2)=(itinerary c.plan (i+1)++xs.take k)++xs[k]::xs.drop (k+1) := by
    rw [itinerary_succ,List.append_assoc,← List.drop_eq_getElem_cons hk,List.take_append_drop]
  have pos := congrArg Pose.cell (pose_at_split v split)
  have l : (itinerary c.plan (i+1)++xs.take k).length=t := by
    simp only [List.length_append,elapsed v.toValid,List.length_take,Nat.min_eq_left (Nat.le_of_lt hk)]; dsimp [k]; omega
  rw [l] at pos
  rw [show (sample c.opening t).cell=xs[k].pose.cell from pos]
  exact in_layer hi he

def sealed (c : Circuit) (n : Nat) (ignored : List Cell) := ignored.all (fun z => !live c n z)

theorem avoids {c : Circuit} (v : Certified c) {n : Nat} {ignored : List Cell}
    (closed : sealed c n ignored=true) {t : Nat} (ht : c.northTime n≤t) : (sample c.opening t).cell∉ignored := by
  intro inside
  have miss := List.all_eq_true.mp closed _ inside
  simp [future_live v ht] at miss

end TurmiteLean.Highways.SquareCaptures
