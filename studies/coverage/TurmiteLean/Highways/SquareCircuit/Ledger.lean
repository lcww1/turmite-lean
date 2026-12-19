import TurmiteLean.Highways.SquareCircuit.Charts

/-! Outside a finite box in diagonal tile coordinates, every visit ledger is
a retiming of its boundary ledger. The stage shift is common to all entries.
Within one group the shift in its copy number is common as well. -/
namespace TurmiteLean.Highways.SquareCircuit

def clip (b : Nat) (x : Int) := max (-(b:Int)) (min (b:Int) x)
def extra (b : Nat) (x : Int) : Nat := (x-clip b x).natAbs
def clipped (b : Nat) (q : Grid) := {q with u:=clip b q.u, v:=clip b q.v}

private theorem axis_clip (d : Trend) {b : Nat} {o : Int} (lo : -(b:Int)<o) (hi : o<b) (x : Int) :
    d.offset o x=(d.offset o (clip b x)).map (· + extra b x) := by
  by_cases left : x < -(b:Int)
  · have c : clip b x= -(b:Int) := by unfold clip; omega
    cases d <;> simp [Trend.offset,extra,c,show o≠x by omega,
      show o≠ -(b:Int) by omega,show ¬ o≤x by omega,show ¬ o≤ -(b:Int) by omega,
      show x≤o by omega,show -(b:Int)≤o by omega] <;> omega
  · by_cases right : (b:Int)<x
    · have c : clip b x=b := by unfold clip; omega
      cases d <;> simp [Trend.offset,extra,c,show o≠x by omega,show o≠(b:Int) by omega,
        show o≤x by omega,show o≤(b:Int) by omega,show ¬x≤o by omega,show ¬(b:Int)≤o by omega] <;> omega
    · have c : clip b x=x := by unfold clip; omega
      simp [extra,c]

def retime (u v : Nat) (m : Mark) : Mark :=
  {m with key:={m.key with stage:=m.key.stage+u+v, copy:=m.key.copy+choose (m.key.group%3) u v}}

private theorem mark_retime (a : Lane) (u v du dv : Nat) :
    a.mark (u+du) (v+dv)=retime du dv (a.mark u v) := by
  have tag : a.tag%3=a.mode.selector := by
    have lt : a.mode.selector<3 := by cases a.mode with
      | sheet b _ _ => cases b <;> simp [Mode.selector]
      | _ => simp [Mode.selector]
    unfold Lane.tag; omega
  simp only [Lane.mark,retime,Mode.stage,tag,Mark.mk.injEq,Key.mk.injEq,choose]
  by_cases h : a.mode.selector=1 <;> by_cases j : a.mode.selector=2 <;> simp [h,j] <;> omega

def Window (ls : List Lane) (b : Nat) : Prop :=
  ∀ a∈ls, -(b:Int)<(grid a.atom.pose.cell).u ∧ (grid a.atom.pose.cell).u<b ∧
    -(b:Int)<(grid a.atom.pose.cell).v ∧ (grid a.atom.pose.cell).v<b

def book (ls : List Lane) (q : Grid) := ls.filterMap (fun a => a.lookup q)

private theorem lifted (ls : List Lane) (b : Nat) (h : Window ls b) (q : Grid) :
    book ls q=(book ls (clipped b q)).map (retime (extra b q.u) (extra b q.v)) := by
  unfold book
  rw [List.map_filterMap]
  have congruent {f g : Lane → Option Mark} {xs : List Lane} (same : ∀ a∈xs, f a=g a) :
      xs.filterMap f=xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons a as' ih =>
      simp only [List.filterMap_cons,same a (by simp),ih (by intro x hx; exact same x (by simp [hx]))]
  apply congruent
  intro a ha
  obtain ⟨lu,uu,lv,uv⟩ := h a ha
  simp only [Lane.lookup,clipped]
  split <;> rename_i guard
  · simp only [guard,↓reduceIte,Option.map_none]
  · simp only [guard]
    rw [axis_clip _ lu uu q.u,axis_clip _ lv uv q.v]
    cases a.mode.axes.1.offset (grid a.atom.pose.cell).u (clip b q.u) <;>
      cases a.mode.axes.2.offset (grid a.atom.pose.cell).v (clip b q.v) <;> simp [mark_retime]

private theorem retime_order (u v : Nat) (a b : Mark) :
    Before (retime u v a).key (retime u v b).key ↔ Before a.key b.key := by
  by_cases h : a.key.group=b.key.group <;> simp [Before,retime,h] <;> omega

private theorem Good.lift {cap : Nat} {ms : List Mark} (h : Good ms cap) (u v : Nat) : Good (ms.map (retime u v)) cap := by
  constructor
  · intro a ha; obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha; exact h.bound a ham
  · intro a ha b hb lt
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha; obtain ⟨b,hbm,rfl⟩ := List.mem_map.mp hb
    exact h.ordered a ham b hbm ((retime_order ..).mp lt)
  · intro b hb pos
    obtain ⟨b,hbm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,ha,eq,lt⟩ := h.prior b hbm pos
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,eq,(retime_order ..).mpr lt⟩

def localCheck (ms : List Mark) (cap : Nat := 15) : Bool :=
  ms.all (fun a => decide (a.old<cap) &&
    ms.all (fun b => decide (Before a.key b.key → a.old<b.old)) &&
    (a.old==0 || ms.any (fun b => decide (b.old+1=a.old ∧ Before b.key a.key))))

private theorem local_sound {cap : Nat} {ms : List Mark} (h : localCheck ms cap=true) : Good ms cap := by
  simp only [localCheck,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq,List.any_eq_true] at h
  exact ⟨fun a ha => (h a ha).1.1,fun a ha => (h a ha).1.2,fun a ha pos => (h a ha).2.resolve_left (by omega)⟩

def indices (b : Nat) : List Int := (List.range (2*b+1)).map (fun (i : Nat) => (i:Int)-b)
def rowCheck (ls : List Lane) (b : Nat) (u : Int) (cap : Nat := 15) : Bool :=
  (indices b).all (fun v => (List.range 4).all (fun i => (List.range 4).all (fun j =>
    localCheck (book ls ⟨u,v,i,j⟩) cap)))

theorem all_ledgers {cap : Nat} {ls : List Lane} {b : Nat} (window : Window ls b)
    (rows : ∀ u∈indices b, rowCheck ls b u cap=true) (z : Cell) : Good (book ls (grid z)) cap := by
  have inside (x : Int) : clip b x ∈ indices b := by
    apply List.mem_map.mpr
    have a : -(b:Int)≤clip b x := by unfold clip; omega
    have c : clip b x≤b := by unfold clip; omega
    exact ⟨(clip b x+b).toNat,List.mem_range.mpr (by omega),by omega⟩
  have h := rows _ (inside (grid z).u)
  simp only [rowCheck,List.all_eq_true] at h
  have ru : (grid z).ru.toNat∈List.range 4 := by simp [grid]; omega
  have rv : (grid z).rv.toNat∈List.range 4 := by simp [grid]; omega
  have selected := h _ (inside (grid z).v) _ ru _ rv
  have rat (x : Int) : ((x%4).toNat:Int)=x%4 := by omega
  have core : Good (book ls (clipped b (grid z))) cap := by
    apply local_sound; simpa only [clipped,grid,rat] using selected
  rw [lifted ls b window (grid z)]
  exact core.lift _ _

end TurmiteLean.Highways.SquareCircuit
