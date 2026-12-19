import TurmiteLean.Highways.SquareCircuit.Motion

/-! Straight side segments and corners of an expanding double lap. A ray
occurs once per stage. A sheet runs between its two diagonal drift vectors. -/
namespace TurmiteLean.Highways.SquareAtlas
open SquareCircuit

structure Anchor where
  base : Pose
  drift : Cell
  deriving DecidableEq, Repr

def Anchor.atStage (a : Anchor) (n : Nat) : Pose :=
  moved a.base (a.drift.1*n,a.drift.2*n)

def Anchor.next (a : Anchor) : Anchor := {a with base:=moved a.base a.drift}

theorem Anchor.next_at (a : Anchor) (n : Nat) : a.next.atStage n=a.atStage (n+1) := by
  simp [Anchor.next,Anchor.atStage,moved,Int.mul_add]; omega

structure Segment where
  group : Group
  first : Pose
  last : Pose

private def drift (m : Mode) (exitSide : Bool) : Cell :=
  match m with
  | .seed => (0,0)
  | .ray u _ => if u then m.delta 1 0 else m.delta 0 1
  | .sheet u _ _ => if u==exitSide then m.delta 1 0 else m.delta 0 1

def anchor (m : Mode) (exitSide : Bool) (p : Pose) : Anchor :=
  let d := drift m exitSide
  match m with
  | .sheet .. => ⟨moved p (-d.1,-d.2),d⟩
  | _ => ⟨p,d⟩

def Segment.start (s : Segment) := anchor s.group.mode false s.first
def Segment.stop (s : Segment) := anchor s.group.mode true s.last

def Segment.compatible (s : Segment) : Bool :=
  match s.group.mode with
  | .seed => false
  | .ray .. => true
  | .sheet .. => decide (s.start.base=s.stop.base)

theorem Segment.chain (s : Segment) (w : Word) (ok : blockOK w s.first s.group.atoms s.last=true)
    (fit : s.compatible=true) (n : Nat) :
    Chain w (s.start.atStage n) (groupRun s.group (n+1)) (s.stop.atStage n) := by
  cases hm : s.group.mode with
  | seed => simp [Segment.compatible,hm] at fit
  | ray u pos =>
    cases u <;> cases pos <;> apply run_chain _ _ ok <;>
      simp [copyPose,hm,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
        Segment.start,Segment.stop,anchor,drift,Anchor.atStage,moved] <;> omega
  | sheet u a b =>
    cases u <;> cases a <;> cases b <;>
      simp [Segment.compatible,Segment.start,Segment.stop,anchor,drift,hm,Mode.delta,Mode.axes,
        trend,Trend.disp,moved] at fit <;>
      apply run_chain _ _ ok <;>
      simp [copyPose,hm,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
        Segment.start,Segment.stop,anchor,drift,Anchor.atStage,moved] <;>
      intros <;> first | omega | (repeat' constructor) <;> first | omega | exact fit.2.symm | exact fit.2

def segmentsOK (w : Word) : List Segment → Anchor → Anchor → Bool
  | [], a, b => decide (a=b)
  | s::ss, a, b => decide (s.start=a) && s.compatible && blockOK w s.first s.group.atoms s.last &&
      segmentsOK w ss s.stop b

theorem segments_chain {w : Word} {a b : Anchor} {ss : List Segment} (ok : segmentsOK w ss a b=true) (n : Nat) :
    Chain w (a.atStage n) (layer (ss.map Segment.group) (n+1)) (b.atStage n) := by
  induction ss generalizing a with
  | nil => simp [segmentsOK] at ok; subst b; exact .nil _
  | cons s ss ih =>
    simp only [segmentsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,fit⟩,block⟩,tail⟩ := ok
    exact (s.chain w block fit n).append (ih tail)

def fixedCost (ss : List Segment) : Nat :=
  (ss.map (fun s => match s.group.mode with | .ray .. => s.group.atoms.length | _ => 0)).sum

def growthCost (ss : List Segment) : Nat :=
  (ss.map (fun s => match s.group.mode with | .sheet .. => s.group.atoms.length | _ => 0)).sum

theorem segments_length (ss : List Segment) (n : Nat) :
    (layer (ss.map Segment.group) (n+1)).length=fixedCost ss+growthCost ss*n := by
  induction ss with
  | nil => simp [fixedCost,growthCost,layer]
  | cons s ss ih =>
    change (groupRun s.group (n+1)++layer (ss.map Segment.group) (n+1)).length=_
    rw [List.length_append,run_length,ih]
    cases h : s.group.mode <;>
      simp [fixedCost,growthCost,h,Mode.copies,Nat.mul_add,Nat.mul_comm] <;> omega

end TurmiteLean.Highways.SquareAtlas
