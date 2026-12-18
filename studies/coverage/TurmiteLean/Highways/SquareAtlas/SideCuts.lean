import TurmiteLean.Highways.SquareAtlas.SharedPath
import TurmiteLean.Highways.DetourAtlas.FirstHits

/-! Physical checkpoints in a certified circuit. Cuts lie between segments, so a
sheet with zero copies at the base stage needs no special case. -/
namespace TurmiteLean.Highways.SquareAtlas.SideCuts
open SquareCircuit GrowingStrips DetourAtlas

def sides (c : Circuit) := c.early ++ c.late
def run (ss : List Segment) (n : Nat) := layer (ss.map Segment.group) (n+1)
def boundary (c : Circuit) (i n : Nat) :=
  c.northTime n + fixedCost ((sides c).take i) + growthCost ((sides c).take i)*n

/-- An outward ceiling grows by two per stage. An inward ceiling on the
opposite signed coordinate gives the lower edge of a moving side strip. -/
def rate (inward : Bool) : Int := if inward then -2 else 2

def ceiling (ss : List Segment) (s : Side) (b : Int) (inward : Bool) : Bool :=
  ss.all fun seg =>
    let m := seg.group.mode
    decide ((m.axes.1 = .fixed ∨ extent s (m.delta 1 0) ≤ rate inward) ∧
            (m.axes.2 = .fixed ∨ extent s (m.delta 0 1) ≤ rate inward)) &&
    seg.group.atoms.all fun a => decide
      (extent s a.pose.cell ≤ b + rate inward * ((m.base : Int)-1))

private theorem displacement {m : Mode} {s : Side} {u v : Nat} {inward : Bool}
    (first : m.axes.1 = .fixed ∨ extent s (m.delta 1 0) ≤ rate inward)
    (second : m.axes.2 = .fixed ∨ extent s (m.delta 0 1) ≤ rate inward)
    (fu : m.axes.1 = .fixed → u=0) (fv : m.axes.2 = .fixed → v=0) :
    extent s (m.delta u v) ≤ rate inward * ((u:Int)+v) := by
  cases hu : m.axes.1 <;> cases hv : m.axes.2 <;> cases s <;> cases inward <;>
    simp_all [Mode.delta,extent,rate,Trend.disp] <;> omega

/-- Every departure in a certified strip satisfies its moving coordinate ceiling. -/
theorem bound_run {ss : List Segment} {s b inward} (ok : ceiling ss s b inward=true)
    {n : Nat} {e : Event} (he : e∈run ss n) : extent s e.pose.cell ≤ b+rate inward*n := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp he
  obtain ⟨seg,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have checked := List.all_eq_true.mp ok seg hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨ax,ay⟩,atoms⟩ := checked
  have atBase := of_decide_eq_true (List.all_eq_true.mp atoms a ha)
  let m := seg.group.mode
  let uv := m.params (n+1) k
  have st : m.base+uv.1+uv.2=n+1 := (params_valid (List.mem_range.mp hk)).1
  have active := (params_valid (List.mem_range.mp hk)).2.2
  have bound := displacement ax ay active.1 active.2
  change extent s (m.delta uv.1 uv.2) ≤ rate inward * ((uv.1:Int)+uv.2) at bound
  change extent s a.pose.cell ≤ b+rate inward*((m.base:Int)-1) at atBase
  change extent s (moved a.pose (m.delta uv.1 uv.2)).cell ≤ _
  have add (z : Cell) : extent s (moved a.pose z).cell = extent s a.pose.cell + extent s z := by
    cases s <;> simp [extent,moved,Int.neg_add]
  rw [add]
  cases inward <;> simp only [rate,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

private theorem split (c : Circuit) (v : Valid c) (n i : Nat) :
    itinerary c.plan (n+2) =
      (itinerary c.plan (n+1) ++ run ((sides c).take i) n) ++ run ((sides c).drop i) n := by
  rw [itinerary_succ,layer_succ v,List.append_assoc]
  apply congrArg (_ ++ ·)
  simpa only [run,sides,List.map_append,layer,List.flatMap_append] using
    congrArg (fun ss => run ss n) (List.take_append_drop i (sides c)).symm

/-- Exact position and incoming heading at a boundary, including a zero-length sheet. -/
theorem at_cut {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    {i : Nat} {corner : Anchor}
    (ok : segmentsOK c.opening ((sides c).take i) c.north corner = true) (n : Nat) :
    (⟨(orbit w (boundary c i n)).cell,(orbit w (boundary c i n)).heading⟩ : Pose) =
      corner.atStage n := by
  have checked := (replay_checkpoint v.ordered v.ledgers (split c v.toValid n i)
    ((full_chain v.toValid n).append (segments_chain ok n))).1
  rw [List.length_append,elapsed v.toValid,run,segments_length,← Nat.add_assoc] at checked
  rw [(state_law v a _).1,(state_law v a _).2.1]
  exact checked

private theorem indexed {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    {n t : Nat} (lt : t < (itinerary c.plan (n+1)).length) :
    (orbit w t).cell = (itinerary c.plan (n+1))[t].pose.cell := by
  let es := itinerary c.plan (n+1)
  have cut : es = es.take t ++ es[t] :: es.drop (t+1) := by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have hh := congrArg Pose.cell (pose_at_split v cut)
  rw [(state_law v a t).1]
  simpa [es,Nat.min_eq_left (Nat.le_of_lt lt)] using hh

/-- The departure history up to a segment boundary, specified by the circuit alone. -/
def cutPrefix (c : Circuit) (i n : Nat) : List Event :=
  itinerary c.plan (n+1) ++ run ((sides c).take i) n

/-- At a cut, every physical cell has exactly the colour obtained from the
certified prefix, including cells outside the current sides. -/
theorem tape_at_cut {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    (i n : Nat) (z : Cell) :
    (orbit w (boundary c i n)).symbols z =
      ((cutPrefix c i n).map (fun e => e.pose.cell)).count z % w.turns.length := by
  let xs := cutPrefix c i n
  have len : xs.length = boundary c i n := by
    simp only [xs,cutPrefix,List.length_append,run,elapsed v.toValid,segments_length,boundary,Nat.add_assoc]
  have history : (List.range (boundary c i n)).map (fun j => (orbit w j).cell) =
      xs.map (fun e => e.pose.cell) := by
    apply List.ext_getElem
    · simp [len]
    · intro k hk _
      have hx : k < xs.length := by simpa [len] using hk
      have cut := split c v.toValid n i
      change itinerary c.plan (n+2) = xs ++ _ at cut
      have ht : k < (itinerary c.plan (n+2)).length := by rw [cut,List.length_append]; omega
      simp only [List.getElem_map,List.getElem_range]
      rw [indexed v a ht]
      simp only [cut,List.getElem_append_left hx]
  rw [(state_law v a _).2.2,← physical_count (global_bound v) w a]
  exact congrArg (fun cs : List Cell => cs.count z % w.turns.length) history

/-- Bound all times in a specified run of adjacent segments on this double lap. -/
theorem on_interval {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    (i count n : Nat) {s : Side} {b : Int} {inward : Bool}
    (ok : ceiling (((sides c).drop i).take count) s b inward = true)
    {t : Nat} (lo : boundary c i n ≤ t)
    (hi : t < boundary c i n + fixedCost (((sides c).drop i).take count) +
      growthCost (((sides c).drop i).take count)*n) :
    extent s (orbit w t).cell ≤ b+rate inward*n := by
  let pre := itinerary c.plan (n+1) ++ run ((sides c).take i) n
  let mid := run (((sides c).drop i).take count) n
  let post := run (((sides c).drop i).drop count) n
  have eqn : itinerary c.plan (n+2) = pre ++ (mid ++ post) := by
    rw [split c v.toValid n i]
    apply congrArg (pre ++ ·)
    simpa only [mid,post,run,List.map_append,layer,List.flatMap_append] using
      congrArg (fun ss => run ss n) (List.take_append_drop count ((sides c).drop i)).symm
  have plen : pre.length=boundary c i n := by simp only [pre,List.length_append,run,elapsed v.toValid,segments_length,boundary,Nat.add_assoc]
  have mlen := segments_length (((sides c).drop i).take count) n
  change mid.length=_ at mlen
  have hp : pre.length ≤ t := plen ▸ lo
  have hm : t-pre.length < mid.length := by omega
  have ht : t < (itinerary c.plan (n+2)).length := by rw [eqn]; simp only [List.length_append]; omega
  rw [indexed v a ht]
  simp only [eqn,List.getElem_append_right hp,List.getElem_append_left hm]
  exact bound_run ok (List.getElem_mem ..)

/-- An absolute frontier record. The three checks cover the blank transient,
all previous double laps, and every earlier segment of the current double lap. -/
theorem before_record {c : Circuit} (v : Certified c) {w : Word} (a : Agrees c.opening w)
    (i n : Nat) {s : Side} {h : Int}
    (seed : (itinerary c.plan 1).all (fun e => decide (extent s e.pose.cell < h))=true)
    (prior : ceiling (sides c) s (h+1) false=true)
    (pre : ceiling ((sides c).take i) s (h-1) false=true)
    {t : Nat} (lt : t < boundary c i n) :
    extent s (orbit w t).cell < h+2*n := by
  let xs := itinerary c.plan (n+1) ++ run ((sides c).take i) n
  have len : xs.length=boundary c i n := by simp only [xs,List.length_append,run,elapsed v.toValid,segments_length,boundary,Nat.add_assoc]
  have hx : t<xs.length := by omega
  have eqn := split c v.toValid n i
  change itinerary c.plan (n+2)=xs++_ at eqn
  have ht : t<(itinerary c.plan (n+2)).length := by rw [eqn,List.length_append]; omega
  rw [indexed v a ht]
  simp only [eqn,List.getElem_append_left hx]
  have mem := List.getElem_mem (l:=xs) (n:=t) (h:=hx)
  rcases List.mem_append.mp mem with prev | curr
  · rw [unroll v.toValid] at prev
    rcases List.mem_append.mp prev with init | hist
    · have hb := of_decide_eq_true (List.all_eq_true.mp seed _ init)
      omega
    · obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp hist
      have earlier := List.mem_range.mp hj
      have hh : xs[t] ∈ run (sides c) j := by simpa [run,sides,layer] using hit
      have bnd := bound_run prior hh
      change _ ≤ h+1+2*j at bnd
      omega
  · have bnd := bound_run pre curr
    change _ ≤ h-1+2*n at bnd
    omega

end TurmiteLean.Highways.SquareAtlas.SideCuts
