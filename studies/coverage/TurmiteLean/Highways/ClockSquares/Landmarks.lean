import TurmiteLean.Highways.ClockSquares.Orbit

/-! The time and position of a chosen departure in every larger double lap.
A copy index can remain fixed or advance by one per double lap. -/
namespace TurmiteLean.Highways.ClockSquares
open SquareCircuit SquareAtlas PrefixCertificate GrowingStrips

structure Course where
  sides : List Segment
  start : Nat
  linear : Nat
  quadratic : Nat

def Course.time (c : Course) (n : Nat) := c.start+c.linear*n+c.quadratic*n*n
def Course.lap (c : Course) (n : Nat) := layer (c.sides.map Segment.group) (n+1)

def Follows (c : Course) (w : Word) : Prop := ∀ n xs e ys, c.lap n=xs++e::ys →
  (⟨(orbit w (c.time n+xs.length)).cell,(orbit w (c.time n+xs.length)).heading⟩ : Pose)=e.pose

def course (l : Layout) (d : Entry) : Course := ⟨l.early++l.late,d.start,l.linear,64⟩
def oldCourse (c : Circuit) : Course := ⟨c.early++c.late,c.entry,c.linear,c.quadratic⟩

theorem follows {l : Layout} (v : l.Valid) {d : Entry} (ok : ready l d=true)
    {w : Word} (a : Agrees d.opening w) : Follows (course l d) w := by
  intro n xs e ys eqn
  have pair : layer (l.early.map Segment.group) (n+1)++layer (l.late.map Segment.group) (n+1)=xs++e::ys := by
    simpa [Course.lap,course,layer] using eqn
  have split : l.path (n+1)=l.path n++(xs++e::ys) := by
    simpa [Layout.path,later,List.range_succ,List.append_assoc] using congrArg (l.path n++·) pair
  let k := (l.path n).length+xs.length
  have hk : k<(l.path (n+1)).length := by simp [split,k]
  have elem : (l.path (n+1))[k]=e := by simp [split,k,List.getElem_append_right]
  have same := pose_on_path v ok a (n+1) k hk
  rw [elem] at same
  simpa [k,path_length v,course,Course.time,Layout.elapsed,Nat.add_assoc] using same

theorem follows_old {c : Circuit} (v : Certified c) : Follows (oldCourse c) c.opening := by
  intro n xs e ys eqn
  have cut : itinerary c.plan (n+2)=(itinerary c.plan (n+1)++xs)++e::ys := by
    rw [itinerary_succ,layer_succ v.toValid,List.append_assoc]
    exact congrArg (_++·) (by simpa [Course.lap,oldCourse,layer] using eqn)
  have pos := pose_at_split v cut
  rw [List.length_append,SquareAtlas.elapsed v.toValid] at pos
  have state := state_law v (self_agrees _) (c.northTime n+xs.length)
  exact (Pose.mk.injEq .. |>.mpr ⟨state.1,state.2.1⟩).trans pos

structure Cursor where
  stage : Nat
  segment : Nat
  copy : Nat
  growing : Bool
  tick : Nat
  deriving DecidableEq, Repr

structure Address where
  mode : Mode
  pose : Pose
  fixed : Nat
  growth : Nat
  width : Nat
  deriving DecidableEq, Repr

def isSheet : Mode → Bool
  | .sheet .. => true
  | _ => false

def resolve (c : Course) (q : Cursor) : Option Address :=
  match c.sides[q.segment]? with
  | none => none
  | some s =>
    match s.group.atoms[q.tick]? with
    | none => none
    | some a =>
      if q.copy<s.group.mode.copies (q.stage+1) then
        if !q.growing || isSheet s.group.mode then
          some ⟨s.group.mode,a.pose,fixedCost (c.sides.take q.segment),growthCost (c.sides.take q.segment),
            s.group.atoms.length⟩
        else none
      else none

def Cursor.index (q : Cursor) (n : Nat) := q.copy + (if q.growing then n else 0)

private theorem copy_ok {m : Mode} {q : Cursor} (base : q.copy<m.copies (q.stage+1))
    (growing : (!q.growing || isSheet m)=true) (n : Nat) :
    q.index n<m.copies (q.stage+n+1) := by
  cases m <;> simp [Mode.copies] at base <;> cases h : q.growing <;> simp_all [Cursor.index,Mode.copies,isSheet] <;> omega

private theorem prefix_at {α β : Type} (xs : List α) (f : α → List β) {i : Nat} {x : α} (h : xs[i]?=some x) :
    ∃ tail, xs.flatMap f=(xs.take i).flatMap f++f x++tail := by
  have lt : i<xs.length := (List.getElem?_eq_some_iff.mp h).choose
  have same := (List.getElem?_eq_getElem lt).symm.trans h
  have cut := List.take_append_drop i xs
  rw [List.drop_eq_getElem_cons lt,Option.some.inj same] at cut
  exact ⟨(xs.drop (i+1)).flatMap f,by simpa [List.append_assoc] using (congrArg (List.flatMap f) cut).symm⟩

theorem at_address {c : Course} {w : Word} (follow : Follows c w) {q : Cursor} {a : Address}
    (ok : resolve c q=some a) (n : Nat) :
    let j := q.stage+n
    let k := q.index n
    let t := c.time j + a.fixed+a.growth*j + a.width*k+q.tick
    let uv := a.mode.params (j+1) k
    (⟨(orbit w t).cell,(orbit w t).heading⟩ : Pose)=moved a.pose (a.mode.delta uv.1 uv.2) := by
  cases sg : c.sides[q.segment]? with
  | none => simp [resolve,sg] at ok
  | some s =>
    cases at' : s.group.atoms[q.tick]? with
    | none => simp [resolve,sg,at'] at ok
    | some atom =>
      by_cases base : q.copy<s.group.mode.copies (q.stage+1)
      case neg => simp [resolve,sg,at',base] at ok
      by_cases grows : (!q.growing || isSheet s.group.mode)=true
      case neg => simp [resolve,sg,at',base,grows] at ok
      simp [resolve,sg,at',base,grows] at ok
      subst a
      let j := q.stage+n
      let k := q.index n
      have hk : k<s.group.mode.copies (j+1) := copy_ok base grows n
      have ht : q.tick<s.group.atoms.length := (List.getElem?_eq_some_iff.mp at').choose
      obtain ⟨rest,outer⟩ := prefix_at c.sides (fun g => groupRun g.group (j+1)) sg
      have ki : (List.range (s.group.mode.copies (j+1)))[k]?=some k := by simp [hk]
      obtain ⟨laterCopies,inner⟩ := prefix_at _ (visit s.group (j+1)) ki
      let first := layer ((c.sides.take q.segment).map Segment.group) (j+1)
      let copies := ((List.range (s.group.mode.copies (j+1))).take k).flatMap (visit s.group (j+1))
      let atoms := (s.group.atoms.take q.tick).map (fun a => (s.group.lane a).event (j+1) k)
      let e := (s.group.lane atom).event (j+1) k
      have hit : c.lap j=(first++copies++atoms)++e::
          ((s.group.atoms.drop (q.tick+1)).map (fun a => (s.group.lane a).event (j+1) k)++laterCopies++rest) := by
        have eqn := List.take_append_drop q.tick s.group.atoms
        rw [List.drop_eq_getElem_cons ht,Option.some.inj ((List.getElem?_eq_getElem ht).symm.trans at')] at eqn
        have block := congrArg (List.map (fun a => (s.group.lane a).event (j+1) k)) eqn
        change _=visit _ _ _ at block
        have out : c.lap j=first++groupRun s.group (j+1)++rest := by
          simpa only [Course.lap,first,layer,List.flatMap_map,Function.comp_def] using outer
        change groupRun _ _=_ at inner
        rw [out,inner,←block]
        simp [first,copies,atoms,e,List.append_assoc]
      have len : copies.length=s.group.atoms.length*k := by
        simp [copies,visit,List.length_flatMap,List.map_const',Nat.min_eq_left (Nat.le_of_lt hk),Nat.mul_comm]
      have seen := follow _ _ _ _ hit
      simp only [List.length_append,len,show atoms.length=q.tick from by simp [atoms,Nat.min_eq_left (Nat.le_of_lt ht)],
        show first.length=_ from segments_length (c.sides.take q.segment) j] at seen
      simpa [j,k,e,Lane.event,Group.lane,Nat.add_assoc] using seen

end TurmiteLean.Highways.ClockSquares
