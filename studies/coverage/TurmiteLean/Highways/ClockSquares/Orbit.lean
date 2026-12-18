import TurmiteLean.Highways.ClockSquares.Layout

namespace TurmiteLean.Highways.ClockSquares
open SquareCircuit SquareAtlas SquareCaptures PrefixCertificate GrowingStrips

private theorem path_succ (l : Layout) (n : Nat) : l.path (n+1)=l.path n++
    (layer (l.early.map Segment.group) (n+1)++layer (l.late.map Segment.group) (n+1)) := by
  simp [Layout.path,later,List.range_succ]

private theorem unroll {l : Layout} (v : l.Valid) (n : Nat) :
    itinerary l.plan (n+1)=l.startEvents++l.path n := by
  induction n with
  | zero => simp [itinerary,Layout.startEvents,Layout.path,later]
  | succ n ih =>
    rw [itinerary_succ,ih,path_succ,List.append_assoc]
    congr 1
    have hm := v.geometry.1
    simp [Layout.plan,Layout.regular,layer,groupRun,hm,Mode.copies]

theorem path_length {l : Layout} (v : l.Valid) (n : Nat) : (l.path n).length=l.elapsed n := by
  obtain ⟨_,_,_,_,_,_,base,grow,_⟩ := v.geometry
  induction n with
  | zero => simp [Layout.path,later,Layout.elapsed]
  | succ n ih =>
    rw [path_succ,List.length_append,List.length_append,ih,segments_length,segments_length]
    have hg := congrArg (·*n) grow
    simp only [Nat.add_mul] at hg
    simp only [Layout.elapsed,Nat.mul_succ,Nat.add_mul]; omega

private theorem path_chain {l : Layout} {d : Entry} (h : compatible l d) (n : Nat) :
    Chain d.opening l.north.base (l.path n) (l.north.atStage n) := by
  induction n with
  | zero => simpa [Layout.path,later,Anchor.atStage,moved] using (Chain.nil (w:=d.opening) l.north.base)
  | succ n ih =>
    rw [path_succ,← Anchor.next_at]
    exact ih.append ((segments_chain h.1 n).append (segments_chain h.2 n))

private theorem outside {l : Layout} (v : l.Valid) {n : Nat} {e : Event} (he : e∈l.path n) :
    e.pose.cell∉l.ignored := by
  intro inside
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
  have layerMem : e∈layer l.regular (i+1) := by
    simpa [Layout.regular,layer] using hi
  obtain ⟨g,hg,ig⟩ := List.mem_flatMap.mp layerMem
  obtain ⟨k,hk,ik⟩ := List.mem_flatMap.mp ig
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ik
  have key := lookup_event (g.lane a) (i+1) k (List.mem_range.mp hk)
  have lane : g.lane a∈lanes l.regular := List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,sealed⟩ := v.geometry
  have miss := List.all_eq_true.mp (List.all_eq_true.mp sealed _ inside) _ lane
  simp [key.1] at miss

private theorem before_event {w : Word} {q stop : Pose} {e : Event} (xs ys : List Event)
    (h : Chain w q (xs++e::ys) stop) : Chain w q xs e.pose := by
  induction xs generalizing q with
  | nil => cases h; exact .nil _
  | cons a as' ih => cases h with | cons _ tail => exact .cons _ (ih tail)

private theorem prefix_reads {l : Layout} (v : l.Valid) {n : Nat} {xs ys : List Event}
    (h : l.path n=xs++ys) (z : Cell) :
    readsAt xs z=List.range' (l.count z) (readsAt xs z).length := by
  have seq := (itinerary_reads v.ordered v.ledgers (n+1) z).1
  rw [unroll v,h] at seq
  simp only [readsAt,List.filter_append,List.map_append] at seq
  change readsAt l.startEvents z++(readsAt xs z++readsAt ys z)=List.range' 0 _ at seq
  obtain ⟨k,_,a,bc⟩ := List.range'_eq_append_iff.mp seq.symm
  have ak := congrArg List.length a
  simp only [List.length_range'] at ak
  obtain ⟨j,_,b,_⟩ := List.range'_eq_append_iff.mp bc.symm
  have bj := congrArg List.length b
  simp only [List.length_range'] at bj
  simpa [Layout.count,ak,bj] using b

private theorem physical_prefix {l : Layout} (v : l.Valid) {d : Entry} (ok : ready l d=true)
    {n : Nat} {xs ys : List Event} {stop : Pose} (h : l.path n=xs++ys)
    (ch : Chain d.opening l.north.base xs stop) :
    (⟨(sample d.opening (d.start+xs.length)).cell,(sample d.opening (d.start+xs.length)).heading⟩ : Pose)=stop ∧
    (sample d.opening (d.start+xs.length)).peak≤d.cap := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,size⟩,peak⟩,pos⟩,dir⟩,fields⟩ := ok
  obtain ⟨cp,cd,cpeak,cb⟩ := replay_sound d.opening d.start
  apply play ch d.start
  · exact Pose.mk.injEq .. |>.mpr ⟨cp.symm.trans pos,cd.symm.trans dir⟩
  · intro z
    by_cases empty : readsAt xs z=[]
    · simp [empty]
    have mem : ∃ e∈xs, e.pose.cell=z := by
      cases u : (xs.filter (fun e => e.pose.cell==z)) with
      | nil => simp [readsAt,u] at empty
      | cons e es =>
        have he : e∈xs.filter (fun e => e.pose.cell==z) := by simp [u]
        obtain ⟨m,p⟩ := List.mem_filter.mp he
        exact ⟨e,m,beq_iff_eq.mp p⟩
    obtain ⟨e,he,rfl⟩ := mem
    have safe := outside v (h ▸ List.mem_append_left ys he)
    rw [←cb,fields_sound fields safe]
    exact prefix_reads v h _
  · intro e he
    have hit : e∈itinerary l.plan (n+1) := by rw [unroll v,h]; simp [he]
    have small := itinerary_bound v.ledgers hit
    omega
  · exact Nat.le_of_eq (cpeak.symm.trans peak)

private theorem motion {l : Layout} {d : Entry} (h : ready l d=true) : compatible l d := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1

theorem checkpoints {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true) (n : Nat) :
    let north := d.start+l.elapsed n
    let south := north+l.southOffset+32*n
    (⟨(sample d.opening north).cell,(sample d.opening north).heading⟩ : Pose)=l.north.atStage n ∧
    (⟨(sample d.opening south).cell,(sample d.opening south).heading⟩ : Pose)=l.south.atStage n ∧
    (sample d.opening north).peak≤d.cap := by
  have north := physical_prefix v h (ys:=[]) (List.append_nil _).symm (path_chain (motion h) n)
  rw [path_length v] at north
  have south := physical_prefix v h (xs:=l.path n++layer (l.early.map Segment.group) (n+1))
    (ys:=layer (l.late.map Segment.group) (n+1)) (by rw [path_succ,List.append_assoc])
    ((path_chain (motion h) n).append (segments_chain (motion h).1 n))
  obtain ⟨_,_,_,_,fixed,growth,_⟩ := v.geometry
  rw [List.length_append,path_length v,segments_length,fixed,growth] at south
  exact ⟨north.1,by simpa [Nat.add_assoc] using south.1,north.2⟩

theorem opening_length {l : Layout} {d : Entry} (h : ready l d=true) : d.opening.turns.length=d.cap := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have sz := h.1.1.1.1.2
  simp [Entry.opening,prefixOf]; omega

theorem bounded {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true) (t : Nat) :
    (sample d.opening t).peak≤d.opening.turns.length := by
  obtain ⟨_,_,_,positive,_⟩ := v.geometry
  have ge := Nat.mul_le_mul_right t (show 1≤l.linear by omega)
  simp only [Nat.one_mul] at ge
  rw [opening_length h]
  exact Nat.le_trans (sample_peak_mono _ (show t≤d.start+l.elapsed t by unfold Layout.elapsed; omega)) (checkpoints v h t).2.2

theorem pose_on_path {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true)
    {w : Word} (a : Agrees d.opening w) (n k : Nat) (hk : k<(l.path n).length) :
    (⟨(orbit w (d.start+k)).cell,(orbit w (d.start+k)).heading⟩ : Pose)=(l.path n)[k].pose := by
  let xs := l.path n
  have cut : xs=xs.take k++xs[k]::xs.drop (k+1) := by
    rw [←List.drop_eq_getElem_cons hk,List.take_append_drop]
  have ch := path_chain (motion h) n
  rw [show l.path n=xs from rfl,cut] at ch
  have phys := (physical_prefix v h cut (before_event _ _ ch)).1
  have len : (xs.take k).length=k := by simp [xs,Nat.min_eq_left (Nat.le_of_lt hk)]
  rw [len] at phys
  have same := visit_bound_transfer d.opening w a _ (bounded v h (d.start+k)) _ (Nat.le_refl _)
  simpa only [same.1,same.2.1] using phys

end TurmiteLean.Highways.ClockSquares
