import Bands

namespace TurmiteLean.Highways.Islands.Edge.Lap
open Memory
open StripMotion (Certificate Checked)
variable (f : Lap)
def outwardTime (a b : Nat) :=
  (0+1)*f.se + (b+1)*4 + (0+1)*f.ne + (a+1)*4
def homeTime (a b : Nat) :=
  (0+1)*f.nw + (b+1)*4 + (0+1)*f.sw + (a+1)*4 + (0+1)*2

variable {f} (e : f.Evidence)
include e
theorem outwardRun : Checked f.p f.Need move SE (state f.start) NW
    (state f.half) f.outwardTime := by
  have a := validLeg e e.first (by omega) (by unfold stop t8 t7 t6 t5 half t3 t2 t1;omega)
  have b := validLeg e e.east (by unfold t1;omega) (by unfold stop t8 t7 t6 t5 half t3 t2;omega)
  have c := validLeg e e.second (by unfold t2 t1;omega) (by unfold stop t8 t7 t6 t5 half t3;omega)
  have d := validLeg e e.north (by unfold t3 t2 t1;omega) (by unfold stop t8 t7 t6 t5 half;omega)
  exact ((a.seq b).seq c).seq d

theorem homeRun : Checked f.p f.Need move NW (state f.half) SE
    (state f.stop) f.homeTime := by
  have a := validLeg e e.third (by unfold half t3 t2 t1;omega) (by unfold stop t8 t7 t6 t5;omega)
  have b := validLeg e e.west (by unfold t5 half t3 t2 t1;omega) (by unfold stop t8 t7 t6;omega)
  have c := validLeg e e.fourth (by unfold t6 t5 half t3 t2 t1;omega) (by unfold stop t8 t7;omega)
  have d := validLeg e e.south (by unfold t7 t6 t5 half t3 t2 t1;omega) (by unfold stop t8;omega)
  have k := validLeg e e.last (by unfold t8 t7 t6 t5 half t3 t2 t1;omega) (by unfold stop;omega)
  exact (((a.seq b).seq c).seq d).seq k

def cert (h : f.Evidence) : Certificate f.p move where
  P := f.Need
  margin := f.m
  nonnegative := by omega
  outside := outside h
  inside := fun _ hz => hz.1
  blank := 0
  entrance := state f.start
  exit := state f.stop
  corner := SE
  duration := fun a b => f.outwardTime a b + f.homeTime a b
  positive := by unfold outwardTime homeTime;omega
  checked := (outwardRun h).seq (homeRun h)
  pose := h.pose
  closure := fun z hz q go => (closed h z hz q go).1
  compare := by
    intro z hz q go
    have same := (closed h z hz q go).2
    exact ⟨fun _ => same,fun far => (fresh h q far).2.symm.trans same⟩

theorem ready : (cert e).Ready 0 0 (state f.start) :=
  (cert e).original fun z far => (fresh e z far).1

def clock (g : Lap) (n : Nat) :=
  g.start+n*(g.se+g.ne+g.nw+g.sw+10+8*n)

theorem exact_clock (n : Nat) :
    f.start+(cert e).clock 0 0 n=f.clock n := by
  induction n with
  | zero => simp [clock,Certificate.clock]
  | succ n ih =>
    rw [Certificate.clock,←Nat.add_assoc,ih,Nat.zero_add]
    change f.clock n+(f.outwardTime n n + f.homeTime n n) = _
    unfold clock homeTime outwardTime
    grind

theorem stage (n : Nat) : (cert e).Ready n n (state (f.clock n)) := by
  have h := (cert e).iterate 0 0 _ (ready e) n
  rw [Nat.zero_add,←time_add,exact_clock] at h
  exact h

/-- Coordinates immediately after the south and north cuts in every lap. -/
theorem samples (n : Nat) :
    Z (f.clock n) = ((Z f.start).1+n,(Z f.start).2-n) ∧
    Z (f.clock n + (f.se+f.ne+8+8*n)) = ((Z f.half).1-n,(Z f.half).2+n) := by
  have s := stage e n
  have a : head (f.clock n) = (head f.start).shift (SE.shift f.p n n) := s.1.1
  have b := ((outwardRun e).transport (outside e) s.1).1.1
  rw [←time_add, show f.outwardTime n n = f.se+f.ne+8+8*n by unfold outwardTime;omega] at b
  have x : Z (f.clock n) = StripMotion.add (Z f.start) (SE.shift f.p n n) :=
    congrArg StripMotion.Pose.loc a
  have y : Z (f.clock n + (f.se+f.ne+8+8*n)) = StripMotion.add (Z f.half) (NW.shift f.p n n) :=
    congrArg StripMotion.Pose.loc b
  rw [x,y]
  simp [StripMotion.add,StripMotion.Corner.shift,StripMotion.signed,StripGeometry.span,
    f.unit,SE,NW,Int.sub_eq_add_neg]

theorem four_edges : BothSides .east ∧ BothSides .north :=
  from_opposite _ _ _ _ (fun n => ⟨_,(samples e n).1⟩) (fun n => ⟨_,(samples e n).2⟩)

theorem no_highway : ¬Highway rule blank ∧ Excursions.DeepRead rule blank :=
  recurring_records (four_edges e).1

end TurmiteLean.Highways.Islands.Edge.Lap
