import Fronts

/- A small executable test of the one-lap conditions, with a soundness
theorem. The recorded data are outside the kernel. No result of compiled
code is used as a proof. -/
namespace TurmiteLean.Highways.Islands.Edge
open StripGeometry (Plan)
open StripMotion (Pose)

structure Trace where
  atTime : Nat → Pose
  initial : Cell → Nat
  final : Cell → Nat

namespace Lap
variable (f : Lap) (v : Trace)

instance (p : Plan) (m : Int) (z : Cell) : Decidable (p.Exterior m z) := by
  unfold Plan.Exterior;infer_instance
instance (s c : Int) (d : Bool) (x : Int) : Decidable (StripMotion.Side s c d x) := by
  unfold StripMotion.Side;split <;> infer_instance
instance (s c x : Int) : Decidable (StripMotion.Middle s c x) := by
  unfold StripMotion.Middle;infer_instance
instance (p : Plan) (q : StripMotion.Section) (z : Cell) : Decidable (q.Foot p z) := by
  cases q <;> unfold StripMotion.Section.Foot <;> infer_instance
instance (p : Plan) (q : StripMotion.Section) (h k : Pose) : Decidable (q.Join p h k) := by
  cases q <;> unfold StripMotion.Section.Join <;> infer_instance

def every (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => if test i then every test i else false

theorem every_ok {test : Nat → Bool} {n : Nat} (h : every test n=true) :
    ∀ i, i<n → test i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every] at h
    split at h
    · rename_i a
      intro i lt
      by_cases b : i=n
      · exact b.symm ▸ a
      exact ih h i (by omega)
    · contradiction

def rays (c x : Int) : List Int :=
  if x<c then [x-1] else if x<c+2 then [x-1,x+1] else [x+1]

def nextCells (z : Cell) :=
  (rays (f.p.across z.2) z.1).flatMap fun x =>
    (rays (f.p.along z.1) z.2).map fun y => (x,y)

theorem ray_ok {c x y : Int} (h : StripGeometry.Axis f.p.step c 1 x y) : y ∈ rays c x := by
  rw [StripGeometry.axis_one f.p.pos,f.unit] at h
  unfold rays;split
  · simp;omega
  split <;> simp <;> omega

theorem includes {z u : Cell} (h : f.p.Expand 1 z u) : u ∈ f.nextCells z :=
  List.mem_flatMap.mpr ⟨_,f.ray_ok h.1,List.mem_map.mpr ⟨_,f.ray_ok h.2,rfl⟩⟩

def rayCheck : Nat → Cell → Bool
  | 0,_ => true
  | k+1,z =>
    if f.p.Exterior f.m z then true else
      (f.nextCells z).all fun u => decide (v.final u=v.initial z) && rayCheck k u

variable {f v}
theorem rayCheck_sound {z : Cell} {d : Nat} (out : f.p.Exterior 0 z)
    (test : rayCheck f v d z=true) (k : Nat) (lt : k<d)
    (x : Cell) (go : f.p.Expand k z x) (inn : ¬f.p.Exterior f.m x)
    (y : Cell) (hop : f.p.Expand 1 x y) : v.final y=v.initial x := by
  induction k generalizing d z with
  | zero =>
    have eq : x=z := Prod.ext (StripGeometry.axis_zero.mp go.1) (StripGeometry.axis_zero.mp go.2)
    subst z
    obtain _|d := d
    · omega
    rw [rayCheck,ite_eq_right inn] at test
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp test y (f.includes hop))).1
  | succ k ih =>
    obtain _|d := d
    · omega
    obtain ⟨u,a,b⟩ := (f.p.compose out).mp go
    have oz := (f.p.outward (m:=f.m) (by omega) out go)
    have sp := StripGeometry.span_pos f.p.pos (k+1)
    have zi : ¬f.p.Exterior f.m z := by
      intro bad
      have := oz.mp bad
      unfold Plan.Exterior at inn this;omega
    rw [rayCheck,ite_eq_right zi] at test
    have good := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp test u (f.includes a))).2
    have h := (f.p.outward_one (m:=0) (by omega) a).mp out
    have pos := f.p.pos
    exact ih (by unfold Plan.Exterior at h ⊢;omega) good (by omega) b

variable (f v)
def scanLeg (q : StripMotion.Section) (t n : Nat) :=
  decide (q.Join f.p (v.atTime t) (v.atTime (t+n))) &&
    every (fun i => decide (q.Foot f.p (v.atTime (t+i)).loc)) n

def scanCell (i : Nat) :=
  let z := (v.atTime (f.start+i)).loc
  decide (f.p.Exterior 0 z) && !decide (f.p.Exterior f.m z) && rayCheck f v f.m z

def check : Bool :=
  decide (v.atTime f.stop = (v.atTime f.start).shift (SE.shift f.p 1 1)) &&
  f.scanLeg v (.fixed SE) f.start f.se &&
  f.scanLeg v (.vertical true true) f.t1 4 &&
  f.scanLeg v (.fixed ⟨true,true⟩) f.t2 f.ne &&
  f.scanLeg v (.horizontal true false) f.t3 4 &&
  f.scanLeg v (.fixed NW) f.half f.nw &&
  f.scanLeg v (.vertical false false) f.t5 4 &&
  f.scanLeg v (.fixed ⟨false,false⟩) f.t6 f.sw &&
  f.scanLeg v (.horizontal false true) f.t7 4 &&
  f.scanLeg v (.fixed SE) f.t8 2 &&
  every (f.scanCell v) (f.stop-f.start)

/-- Data fidelity only. The snapshot lookups on the interior are irrelevant. -/
structure Faithful : Prop where
  prior : ∀ i, i<f.start → ¬f.p.Exterior f.m (Z i)
  poses : ∀ t, f.start≤t → t≤f.stop → v.atTime t=head t
  initial : ∀ z, f.p.Exterior 0 z → v.initial z=tape f.start z
  final : ∀ z, f.p.Exterior 0 z → v.final z=tape f.stop z

variable {f v}
theorem leg_ok (obs : f.Faithful v) {t n : Nat} {q : StripMotion.Section}
    (l : f.start≤t) (u : t+n≤f.stop) (ok : f.scanLeg v q t n=true) :
    f.Leg q t n := by
  simp only [scanLeg,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro i lt
    have a := of_decide_eq_true (every_ok ok.2 i lt)
    rw [obs.poses _ (by omega) (by omega)] at a
    exact a
  · rw [← obs.poses _ l (by omega),← obs.poses _ (by omega) u]
    exact ok.1

theorem accepted (obs : f.Faithful v) (ok : f.check v=true) : f.Evidence := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,a⟩,b⟩,c⟩,d⟩,e⟩,g⟩,h⟩,j⟩,k⟩,all⟩ := ok
  have line (i : Nat) (lo : f.start≤i) (hi : i<f.stop) :
      (f.p.Exterior 0 (Z i) ∧ ¬f.p.Exterior f.m (Z i)) ∧ rayCheck f v f.m (Z i)=true := by
    have s := every_ok all (i-f.start) (by omega)
    simp only [scanCell,Nat.add_sub_of_le lo,obs.poses i lo (by omega),
      Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at s
    exact s
  have le : f.start≤f.stop := by unfold stop t8 t7 t6 t5 half t3 t2 t1;omega
  rw [obs.poses _ le (by omega),obs.poses _ (by omega) le] at pos
  have h1 : f.t1=f.start+f.se := rfl
  have h2 : f.t2=f.t1+4 := rfl
  have h3 : f.t3=f.t2+f.ne := rfl
  have h4 : f.half=f.t3+4 := rfl
  have h5 : f.t5=f.half+f.nw := rfl
  have h6 : f.t6=f.t5+4 := rfl
  have h7 : f.t7=f.t6+f.sw := rfl
  have h8 : f.t8=f.t7+4 := rfl
  have h9 : f.stop=f.t8+2 := rfl
  refine ⟨obs.prior,fun i l r => (line i l r).1,?_,pos,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i l r m lt z go inn y hop
    have ⟨⟨out,_⟩,verified⟩ := line i l r
    have done := rayCheck_sound out verified m lt z go inn y hop
    have oz := (f.p.outward (m:=0) (by omega) out go).mp out
    have sp := StripGeometry.span_pos f.p.pos m
    have z0 : f.p.Exterior 0 z := by unfold Plan.Exterior at oz ⊢;omega
    have oy := (f.p.outward_one (m:=0) (by omega) hop).mp z0
    have step := f.p.pos
    have y0 : f.p.Exterior 0 y := by unfold Plan.Exterior at oy ⊢;omega
    rwa [←obs.final _ y0,←obs.initial _ z0]
  · exact leg_ok obs (by omega) (by omega) a
  · exact leg_ok obs (by omega) (by omega) b
  · exact leg_ok obs (by omega) (by omega) c
  · exact leg_ok obs (by omega) (by omega) d
  · exact leg_ok obs (by omega) (by omega) e
  · exact leg_ok obs (by omega) (by omega) g
  · exact leg_ok obs (by omega) (by omega) h
  · exact leg_ok obs (by omega) (by omega) j
  · exact leg_ok obs (by omega) (by omega) k

theorem check_implies_both (obs : f.Faithful v) (ok : f.check v=true) :
    BothSides .east ∧ BothSides .north := four_edges (accepted obs ok)
end Lap
end TurmiteLean.Highways.Islands.Edge
