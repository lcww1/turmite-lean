import TurmiteLean.Highways.SquareAtlas.SharedPath

/-! The largest raw turn index read after the seed, including a witness in
every double lap. This can be much smaller than the lifetime departure bound. -/
namespace TurmiteLean.Highways.SquareAtlas
open SquareCircuit PrefixCertificate GrowingStrips

private theorem count_prefix {c : Circuit} (v : Certified c) {n : Nat} {xs ys : List Event}
    (eqn : itinerary c.plan (n+1)=xs++ys) (z : Cell) :
    (sample c.opening xs.length).count z=(readsAt xs z).length := by
  have path : (List.range xs.length).map (fun t => (orbit c.opening t).cell)=xs.map (fun e => e.pose.cell) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hit : i<xs.length := by simpa using hi
      have decomp : itinerary c.plan (n+1)=xs.take i++xs[i]::(xs.drop (i+1)++ys) := by
        rw [eqn,← List.cons_append,← List.drop_eq_getElem_cons hit,← List.append_assoc,List.take_append_drop]
      have loc := congrArg Pose.cell (pose_at_split v decomp)
      simp only [List.length_take,Nat.min_eq_left (Nat.le_of_lt hit)] at loc
      simpa using (state_law v (self_agrees _) i).1.trans loc
  rw [← physical_count (global_bound v) c.opening (self_agrees _) xs.length z]
  simp only [physicalDepartures,path,List.count_eq_countP,List.countP_eq_length_filter,readsAt,List.length_map]
  simp [List.filter_map,Function.comp_def]

theorem read_at_split {c : Circuit} (v : Certified c) {n : Nat} {xs ys : List Event} {e : Event}
    (eqn : itinerary c.plan (n+1)=xs++e::ys) :
    (sample c.opening xs.length).read=e.mark.old := by
  let z := e.pose.cell
  have eqFull := (itinerary_reads v.ordered v.ledgers (n+1) z).1
  have decomp : itinerary c.plan (n+1)=(xs++[e])++ys := by simpa using eqn
  rw [decomp] at eqFull
  have split : readsAt ((xs++[e])++ys) z=readsAt (xs++[e]) z++readsAt ys z := by simp only [readsAt,List.filter_append,List.map_append]
  rw [split] at eqFull
  obtain ⟨k,_,hr,_⟩ := List.range'_eq_append_iff.mp eqFull.symm
  have len := congrArg List.length hr
  have last := congrArg List.getLast? hr
  simp [readsAt,z,List.getLast?_range'] at len last
  have pos := congrArg Pose.cell (pose_at_split v eqn)
  change (sample c.opening xs.length).count (sample c.opening xs.length).cell=_
  rw [show (sample c.opening xs.length).cell=e.pose.cell from pos,count_prefix v eqn]
  simp only [readsAt,List.length_map]; subst k; simp at last; omega

def TailCheck (c : Circuit) (r : Nat) : Bool :=
  let gs := (c.early++c.late).map Segment.group
  gs.all (fun g => g.atoms.all (fun a => decide (a.old≤r))) &&
    gs.any (fun g => (match g.mode with | .ray .. => true | _ => false) && g.atoms.any (fun a => a.old==r))

private theorem layer_bound {c : Circuit} {r : Nat} (ok : TailCheck c r=true) {n : Nat} {e : Event}
    (h : e∈layer ((c.early++c.late).map Segment.group) (n+1)) : e.mark.old≤r := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  simp only [TailCheck,Bool.and_eq_true] at ok
  have allOK := ok.1
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allOK g hg) a ha)

private theorem layer_attains {c : Circuit} {r : Nat} (ok : TailCheck c r=true) (n : Nat) :
    ∃ e∈layer ((c.early++c.late).map Segment.group) (n+1), e.mark.old=r := by
  simp only [TailCheck,Bool.and_eq_true] at ok
  obtain ⟨g,hg,h⟩ := List.any_eq_true.mp ok.2
  simp only [Bool.and_eq_true] at h
  obtain ⟨ray,has⟩ := h
  obtain ⟨a,ha,old⟩ := List.any_eq_true.mp has
  have k : 0∈List.range (g.mode.copies (n+1)) := by
    cases hm : g.mode <;> simp_all [Mode.copies]
  exact ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr ⟨0,k,List.mem_map.mpr ⟨a,ha,rfl⟩⟩⟩,beq_iff_eq.mp old⟩

theorem tail_reads {c : Circuit} (v : Certified c) {r : Nat} (ok : TailCheck c r=true) :
    (∀ t≥c.entry, (sample c.opening t).read≤r) ∧
    (∀ after, ∃ t≥after, (sample c.opening t).read=r) := by
  have initLen : (itinerary c.plan 1).length=c.entry := by simpa [Circuit.northTime] using elapsed v.toValid 0
  constructor
  · intro t ht
    let n := t+1
    let k := t-c.entry
    let xs := later c.early c.late n
    have lengthEq := congrArg List.length (unroll v.toValid n)
    rw [elapsed v.toValid,List.length_append,initLen] at lengthEq
    have ge := north_ge v.toValid n
    have ht' : t<n := by simp [n]
    have hk : k<xs.length := by dsimp only [xs,k]; omega
    have mem := List.getElem_mem hk
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (show xs[k]∈later c.early c.late n from mem)
    have small := layer_bound ok (n:=i) (e:=xs[k]) (by simpa only [layer,List.map_append,List.flatMap_append] using hi)
    have split : itinerary c.plan (n+1)=(itinerary c.plan 1++xs.take k)++xs[k]::xs.drop (k+1) := by
      rw [unroll v.toValid,List.append_assoc,← List.drop_eq_getElem_cons hk,List.take_append_drop]
    have read := read_at_split v split
    have len : (itinerary c.plan 1++xs.take k).length=t := by
      simp only [List.length_append,initLen,List.length_take,Nat.min_eq_left (Nat.le_of_lt hk)]; dsimp [k]; omega
    rw [len] at read; omega
  · intro after
    obtain ⟨e,he,hr⟩ := layer_attains ok after
    have mem : e∈layer c.plan (after+1) := by
      rw [layer_succ v.toValid]; simpa [layer] using he
    obtain ⟨xs,ys,split⟩ := List.append_of_mem mem
    have eqn : itinerary c.plan (after+2)=(itinerary c.plan (after+1)++xs)++e::ys := by
      rw [itinerary_succ,split,List.append_assoc]
    have h := read_at_split v eqn
    refine ⟨_,?_,h.trans hr⟩
    rw [List.length_append,elapsed v.toValid]; have := north_ge v.toValid after; omega

end TurmiteLean.Highways.SquareAtlas
