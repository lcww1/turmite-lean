import TurmiteLean.Highways.DetourAtlas.Fragments

/-! An absolute first hit is certified by bounding every earlier departure,
including the independently replayed blank transient. -/
namespace TurmiteLean.Highways.DetourAtlas
open SquareCircuit SquareAtlas ClockSquares SquareCaptures PrefixCertificate GrowingStrips
attribute [local instance] lexOrd

def extent : Side → Cell → Int
  | .north, z => z.2
  | .east, z => z.1
  | .south, z => -z.2
  | .west, z => -z.1

private theorem extent_moved (s : Side) (p : Pose) (v : Cell) :
    extent s (moved p v).cell=extent s p.cell+extent s v := by
  cases s <;> simp [extent,moved,Int.neg_add]

private theorem delta_bound (s : Side) (m : Mode) (u v : Nat) :
    extent s (m.delta u v)≤2*((u:Int)+v) := by
  cases a : m.axes.1 <;> cases b : m.axes.2 <;> cases s <;>
    simp [Mode.delta,a,b,extent,Trend.disp] <;> omega

private theorem extent_scaled (s : Side) (v : Cell) (n : Nat) :
    extent s (v.1*n,v.2*n)=extent s v*n := by
  cases s <;> simp [extent,Int.neg_mul]

def inBox (ss : List Segment) (s : Side) (b : Int) : Bool :=
  ss.all fun seg => seg.group.atoms.all fun a =>
    decide (extent s a.pose.cell ≤ b+2*((seg.group.mode.base:Int)-1))

private theorem bound_layer {ss : List Segment} {s b} (ok : inBox ss s b=true)
    {n : Nat} {e : Event} (he : e∈layer (ss.map Segment.group) (n+1)) :
    extent s e.pose.cell≤b+2*n := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp he
  obtain ⟨seg,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have pos := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok seg hs) a ha)
  let m := seg.group.mode
  let uv := m.params (n+1) k
  have st : m.base+uv.1+uv.2=n+1 := (params_valid (List.mem_range.mp hk)).1
  change extent s (moved a.pose (m.delta uv.1 uv.2)).cell≤_
  rw [extent_moved]
  have bound := delta_bound s m uv.1 uv.2
  change extent s a.pose.cell≤b+2*((m.base:Int)-1) at pos
  omega

def sections (l : Layout) := l.early++l.late

private theorem stages (l : Layout) (n : Nat) : l.path n=
    (List.range n).flatMap (fun j => layer ((sections l).map Segment.group) (j+1)) := by
  simp [Layout.path,later,sections,layer]

structure Gate where
  side : Side
  height : Int
  cut : Nat
  cursor : Cursor
  law : Law

def Gate.prefix (l : Layout) (g : Gate) := (sections l).take g.cut

def Gate.ok (l : Layout) (g : Gate) : Bool :=
  let j := g.cursor.stage
  let pre := g.prefix l
  decide (measure (originCourse l) g.cursor=some g.law ∧ g.law.quadratic=64 ∧
    extent g.side g.law.base.cell=g.height ∧ extent g.side g.law.drift=2 ∧
    g.law.start=l.elapsed j+fixedCost pre+growthCost pre*j ∧
    g.law.linear=l.linear+128*j+growthCost pre) &&
  inBox (sections l) g.side (g.height+1-2*j) &&
  inBox pre g.side (g.height-1-2*j)

def seedInside (d : Entry) (s : Side) (height : Int) : Bool :=
  (SquareCaptures.replay d.opening d.start).board.toList.all (fun x => decide (extent s x.1<height))

private theorem transient {d : Entry} {s : Side} {height : Int} (ok : seedInside d s height=true)
    {w : Word} (a : Agrees d.opening w) (lim : ∀ t, (sample d.opening t).peak≤d.opening.turns.length)
    {t : Nat} (lt : t<d.start) : extent s (orbit w t).cell<height := by
  let z := (orbit w t).cell
  have mem : z∈(List.range d.start).map (fun j => (orbit w j).cell) :=
    List.mem_map.mpr ⟨t,List.mem_range.mpr lt,rfl⟩
  have pos : 0<physicalDepartures w d.start z := List.count_pos_iff.mpr mem
  rw [physical_count lim w a,←(replay_sound d.opening d.start).2.2.2 z] at pos
  cases h : (SquareCaptures.replay d.opening d.start).board[z]? with
  | none => simp [Snapshot.count,h] at pos
  | some v =>
    exact of_decide_eq_true (List.all_eq_true.mp ok (z,v) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))

/-- The timestamp is the first physical visit to this signed coordinate level from blank. -/
theorem actual_first {l : Layout} {d : Entry} (v : l.Valid) (rd : ready l d=true)
    {g : Gate} (ok : g.ok l=true) (seed : seedInside d g.side g.height=true)
    {w : Word} (a : Agrees d.opening w) (n : Nat) :
    let T := d.start+g.law.time n
    extent g.side (orbit w T).cell=g.height+2*n ∧ ∀ t<T, extent g.side (orbit w t).cell<g.height+2*n := by
  simp only [Gate.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos,quad,base,rate,start,lin⟩,previous⟩,before⟩ := ok
  have head := congrArg (fun p : Pose => extent g.side p.cell) (measured_new v rd a pos n)
  change extent g.side (orbit w (d.start+g.law.time n)).cell=extent g.side (g.law.pose n).cell at head
  rw [Law.pose,extent_moved,extent_scaled,base,rate] at head
  refine ⟨head,?_⟩
  intro t ht
  by_cases early : t<d.start
  · have h := transient seed a (bounded v rd) early
    omega
  let j := g.cursor.stage+n
  let blocks := (sections l).map Segment.group
  let P := l.path j++layer ((g.prefix l).map Segment.group) (j+1)
  let Q := layer (((sections l).drop g.cut).map Segment.group) (j+1)
  have cut : l.path (j+1)=P++Q := by
    have split := List.take_append_drop g.cut (sections l)
    rw [stages,List.range_succ,List.flatMap_append]
    change _++(layer blocks (j+1)++[])=_
    rw [List.append_nil,←stages]
    have tail := congrArg (fun ss : List Segment => layer (ss.map Segment.group) (j+1)) split
    simpa only [P,Q,blocks,Gate.prefix,List.map_append,layer,List.flatMap_append,List.append_assoc] using
      congrArg (l.path j++·) tail.symm
  have length : P.length=g.law.time n := by
    simp only [P,List.length_append,path_length v,segments_length,j,Law.time,start,lin,quad,Layout.elapsed]
    grind
  let idx := t-d.start
  have idxLt : idx<P.length := by dsimp [idx]; omega
  have full : idx<(l.path (j+1)).length := by rw [cut,List.length_append]; omega
  have hit := congrArg Pose.cell (pose_on_path v rd a (j+1) idx full)
  rw [show d.start+idx=t by dsimp [idx]; omega] at hit
  have same : (l.path (j+1))[idx]=P[idx] := by simp [cut,List.getElem_append_left,idxLt]
  rw [same] at hit
  change (orbit w t).cell=P[idx].pose.cell at hit
  rw [hit]
  have member : P[idx]∈P := List.getElem_mem ..
  rcases List.mem_append.mp member with old | within
  · rw [stages] at old
    obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp old
    have lt' := List.mem_range.mp hi
    have cap := bound_layer previous hh
    dsimp only [j] at lt'
    omega
  · have cap := bound_layer before within
    dsimp only [j] at cap
    omega

def gateOf (s : Side) (q : Cursor) (law : Law) : Gate :=
  ⟨s,extent s law.base.cell,q.segment,q,law⟩

def recordGates (k : Lap) : List Gate :=
  gateOf .north k.northCursor k.north :: k.sites.filterMap (fun f => do
    let .frontier side := f.site | none
    let q ← f.cursors.head?
    return gateOf side q (f.atTick k 0))

def seedBox (d : Entry) : Bool :=
  (SquareCaptures.replay d.opening d.start).board.toList.all (fun x =>
    decide (-20<x.1.1 ∧ x.1.1<20 ∧ -20<x.1.2 ∧ x.1.2<20))

theorem seedInside_of_box {d : Entry} (ok : seedBox d=true) (s : Side) {h : Int} (hh : 20≤h) :
    seedInside d s h=true := by
  apply List.all_eq_true.mpr
  intro x hx
  have box := of_decide_eq_true (List.all_eq_true.mp ok x hx)
  apply decide_eq_true
  cases s <;> dsimp [extent] <;> omega

end TurmiteLean.Highways.DetourAtlas
