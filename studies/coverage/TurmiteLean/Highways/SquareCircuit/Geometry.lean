import TurmiteLean.Highways.SquareCircuit.Data
import TurmiteLean.Highways.SquareCircuit.Motion

/-! The seed, the southern checkpoint, and the joins of every expanding double lap. -/
namespace TurmiteLean.Highways.SquareCircuit.SquareRule

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def affine (x y dx dy : Int) (h : Side) (n : Nat) : Pose := ⟨(x+dx*n,y+dy*n),h⟩
def corner1 := affine (-3) (5) (-2) (2) .north
def corner2 := affine (1) (3) (-2) (2) .south
def corner3 := affine (1) (3) (2) (2) .south
def corner4 := affine (8) (1) (2) (2) .east
def corner5 := affine (8) (1) (2) (-2) .east
def corner6 := affine (5) (-7) (2) (-2) .south
def corner7 := affine (4) (-5) (2) (-2) .west
def corner8 := affine (4) (-5) (-2) (-2) .west
def corner9 := affine (-6) (1) (-2) (-2) .west
def corner10 := affine (-6) (1) (-2) (2) .west
def corner11 := affine (-2) (6) (-2) (2) .north
def corner12 := affine (0) (4) (-2) (2) .south
def corner13 := affine (0) (4) (2) (2) .south
def corner14 := affine (9) (4) (2) (2) .east
def corner15 := affine (7) (3) (2) (2) .south
def corner16 := affine (7) (3) (2) (-2) .south
def corner17 := affine (2) (-8) (2) (-2) .south
def corner18 := affine (2) (-8) (-2) (-2) .south
def corner19 := affine (-7) (-6) (-2) (-2) .west
def corner20 := affine (-5) (-4) (-2) (-2) .east
def corner21 := affine (-5) (-4) (-2) (2) .east

private theorem mode0 : g0.mode=.seed := rfl
private theorem len0 : g0.atoms.length=454 := rfl
private theorem mode1 : g1.mode=.ray false false := rfl
private theorem len1 : g1.atoms.length=24 := rfl
private theorem mode2 : g2.mode=.sheet true true false := rfl
private theorem len2 : g2.atoms.length=16 := rfl
private theorem mode3 : g3.mode=.ray true true := rfl
private theorem len3 : g3.atoms.length=29 := rfl
private theorem mode4 : g4.mode=.sheet false true true := rfl
private theorem len4 : g4.atoms.length=16 := rfl
private theorem mode5 : g5.mode=.ray false true := rfl
private theorem len5 : g5.atoms.length=31 := rfl
private theorem mode6 : g6.mode=.ray false true := rfl
private theorem len6 : g6.atoms.length=9 := rfl
private theorem mode7 : g7.mode=.sheet true false true := rfl
private theorem len7 : g7.atoms.length=16 := rfl
private theorem mode8 : g8.mode=.ray true false := rfl
private theorem len8 : g8.atoms.length=52 := rfl
private theorem mode9 : g9.mode=.sheet false false false := rfl
private theorem len9 : g9.atoms.length=16 := rfl
private theorem mode10 : g10.mode=.ray false false := rfl
private theorem len10 : g10.atoms.length=25 := rfl
private theorem mode11 : g11.mode=.ray false false := rfl
private theorem len11 : g11.atoms.length=12 := rfl
private theorem mode12 : g12.mode=.sheet true true false := rfl
private theorem len12 : g12.atoms.length=16 := rfl
private theorem mode13 : g13.mode=.ray true true := rfl
private theorem len13 : g13.atoms.length=29 := rfl
private theorem mode14 : g14.mode=.ray true true := rfl
private theorem len14 : g14.atoms.length=9 := rfl
private theorem mode15 : g15.mode=.sheet false true true := rfl
private theorem len15 : g15.atoms.length=16 := rfl
private theorem mode16 : g16.mode=.ray false true := rfl
private theorem len16 : g16.atoms.length=46 := rfl
private theorem mode17 : g17.mode=.sheet true false true := rfl
private theorem len17 : g17.atoms.length=16 := rfl
private theorem mode18 : g18.mode=.ray true false := rfl
private theorem len18 : g18.atoms.length=37 := rfl
private theorem mode19 : g19.mode=.ray true false := rfl
private theorem len19 : g19.atoms.length=20 := rfl
private theorem mode20 : g20.mode=.sheet false false false := rfl
private theorem len20 : g20.atoms.length=16 := rfl
private theorem mode21 : g21.mode=.ray false false := rfl
private theorem len21 : g21.atoms.length=41 := rfl

private theorem block0 : blockOK opening ⟨(0,0),.north⟩ g0.atoms ⟨(-3,5),.north⟩=true := by decide +kernel
private theorem block1 : blockOK opening ⟨(-3,5),.north⟩ g1.atoms ⟨(1,3),.south⟩=true := by decide +kernel
private theorem block2 : blockOK opening ⟨(-1,5),.south⟩ g2.atoms ⟨(3,5),.south⟩=true := by decide +kernel
private theorem block3 : blockOK opening ⟨(1,3),.south⟩ g3.atoms ⟨(8,1),.east⟩=true := by decide +kernel
private theorem block4 : blockOK opening ⟨(10,3),.east⟩ g4.atoms ⟨(10,-1),.east⟩=true := by decide +kernel
private theorem block5 : blockOK opening ⟨(8,1),.east⟩ g5.atoms ⟨(5,-7),.south⟩=true := by decide +kernel
private theorem block6 : blockOK opening ⟨(5,-7),.south⟩ g6.atoms ⟨(4,-5),.west⟩=true := by decide +kernel
private theorem block7 : blockOK opening ⟨(6,-7),.west⟩ g7.atoms ⟨(2,-7),.west⟩=true := by decide +kernel
private theorem block8 : blockOK opening ⟨(4,-5),.west⟩ g8.atoms ⟨(-6,1),.west⟩=true := by decide +kernel
private theorem block9 : blockOK opening ⟨(-8,-1),.west⟩ g9.atoms ⟨(-8,3),.west⟩=true := by decide +kernel
private theorem block10 : blockOK opening ⟨(-6,1),.west⟩ g10.atoms ⟨(-2,6),.north⟩=true := by decide +kernel
private theorem block11 : blockOK opening ⟨(-2,6),.north⟩ g11.atoms ⟨(0,4),.south⟩=true := by decide +kernel
private theorem block12 : blockOK opening ⟨(-2,6),.south⟩ g12.atoms ⟨(2,6),.south⟩=true := by decide +kernel
private theorem block13 : blockOK opening ⟨(0,4),.south⟩ g13.atoms ⟨(9,4),.east⟩=true := by decide +kernel
private theorem block14 : blockOK opening ⟨(9,4),.east⟩ g14.atoms ⟨(7,3),.south⟩=true := by decide +kernel
private theorem block15 : blockOK opening ⟨(9,5),.south⟩ g15.atoms ⟨(9,1),.south⟩=true := by decide +kernel
private theorem block16 : blockOK opening ⟨(7,3),.south⟩ g16.atoms ⟨(2,-8),.south⟩=true := by decide +kernel
private theorem block17 : blockOK opening ⟨(4,-10),.south⟩ g17.atoms ⟨(0,-10),.south⟩=true := by decide +kernel
private theorem block18 : blockOK opening ⟨(2,-8),.south⟩ g18.atoms ⟨(-7,-6),.west⟩=true := by decide +kernel
private theorem block19 : blockOK opening ⟨(-7,-6),.west⟩ g19.atoms ⟨(-5,-4),.east⟩=true := by decide +kernel
private theorem block20 : blockOK opening ⟨(-7,-6),.east⟩ g20.atoms ⟨(-7,-2),.east⟩=true := by decide +kernel
private theorem block21 : blockOK opening ⟨(-5,-4),.east⟩ g21.atoms ⟨(-5,7),.north⟩=true := by decide +kernel

private theorem seed : Chain opening ⟨(0,0),.north⟩ (groupRun g0 0) (corner1 0) := by
  apply run_chain g0 0 block0 <;> simp [copyPose,mode0,Mode.params,Mode.copies,Mode.delta,Mode.axes,Trend.disp,moved,corner1,affine]

private theorem run1 (n : Nat) : Chain opening (corner1 n) (groupRun g1 (n+1)) (corner2 n) := by
  apply run_chain g1 (n+1) block1 <;>
    simp [copyPose,mode1,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner1,corner2,affine] <;> omega

private theorem run2 (n : Nat) : Chain opening (corner2 n) (groupRun g2 (n+1)) (corner3 n) := by
  apply run_chain g2 (n+1) block2 <;>
    simp [copyPose,mode2,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner2,corner3,affine] <;> omega

private theorem run3 (n : Nat) : Chain opening (corner3 n) (groupRun g3 (n+1)) (corner4 n) := by
  apply run_chain g3 (n+1) block3 <;>
    simp [copyPose,mode3,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner3,corner4,affine] <;> omega

private theorem run4 (n : Nat) : Chain opening (corner4 n) (groupRun g4 (n+1)) (corner5 n) := by
  apply run_chain g4 (n+1) block4 <;>
    simp [copyPose,mode4,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner4,corner5,affine] <;> omega

private theorem run5 (n : Nat) : Chain opening (corner5 n) (groupRun g5 (n+1)) (corner6 n) := by
  apply run_chain g5 (n+1) block5 <;>
    simp [copyPose,mode5,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner5,corner6,affine] <;> omega

private theorem run6 (n : Nat) : Chain opening (corner6 n) (groupRun g6 (n+1)) (corner7 n) := by
  apply run_chain g6 (n+1) block6 <;>
    simp [copyPose,mode6,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner6,corner7,affine] <;> omega

private theorem run7 (n : Nat) : Chain opening (corner7 n) (groupRun g7 (n+1)) (corner8 n) := by
  apply run_chain g7 (n+1) block7 <;>
    simp [copyPose,mode7,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner7,corner8,affine] <;> omega

private theorem run8 (n : Nat) : Chain opening (corner8 n) (groupRun g8 (n+1)) (corner9 n) := by
  apply run_chain g8 (n+1) block8 <;>
    simp [copyPose,mode8,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner8,corner9,affine] <;> omega

private theorem run9 (n : Nat) : Chain opening (corner9 n) (groupRun g9 (n+1)) (corner10 n) := by
  apply run_chain g9 (n+1) block9 <;>
    simp [copyPose,mode9,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner9,corner10,affine] <;> omega

private theorem run10 (n : Nat) : Chain opening (corner10 n) (groupRun g10 (n+1)) (corner11 n) := by
  apply run_chain g10 (n+1) block10 <;>
    simp [copyPose,mode10,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner10,corner11,affine] <;> omega

private theorem run11 (n : Nat) : Chain opening (corner11 n) (groupRun g11 (n+1)) (corner12 n) := by
  apply run_chain g11 (n+1) block11 <;>
    simp [copyPose,mode11,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner11,corner12,affine] <;> omega

private theorem run12 (n : Nat) : Chain opening (corner12 n) (groupRun g12 (n+1)) (corner13 n) := by
  apply run_chain g12 (n+1) block12 <;>
    simp [copyPose,mode12,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner12,corner13,affine] <;> omega

private theorem run13 (n : Nat) : Chain opening (corner13 n) (groupRun g13 (n+1)) (corner14 n) := by
  apply run_chain g13 (n+1) block13 <;>
    simp [copyPose,mode13,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner13,corner14,affine] <;> omega

private theorem run14 (n : Nat) : Chain opening (corner14 n) (groupRun g14 (n+1)) (corner15 n) := by
  apply run_chain g14 (n+1) block14 <;>
    simp [copyPose,mode14,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner14,corner15,affine] <;> omega

private theorem run15 (n : Nat) : Chain opening (corner15 n) (groupRun g15 (n+1)) (corner16 n) := by
  apply run_chain g15 (n+1) block15 <;>
    simp [copyPose,mode15,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner15,corner16,affine] <;> omega

private theorem run16 (n : Nat) : Chain opening (corner16 n) (groupRun g16 (n+1)) (corner17 n) := by
  apply run_chain g16 (n+1) block16 <;>
    simp [copyPose,mode16,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner16,corner17,affine] <;> omega

private theorem run17 (n : Nat) : Chain opening (corner17 n) (groupRun g17 (n+1)) (corner18 n) := by
  apply run_chain g17 (n+1) block17 <;>
    simp [copyPose,mode17,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner17,corner18,affine] <;> omega

private theorem run18 (n : Nat) : Chain opening (corner18 n) (groupRun g18 (n+1)) (corner19 n) := by
  apply run_chain g18 (n+1) block18 <;>
    simp [copyPose,mode18,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner18,corner19,affine] <;> omega

private theorem run19 (n : Nat) : Chain opening (corner19 n) (groupRun g19 (n+1)) (corner20 n) := by
  apply run_chain g19 (n+1) block19 <;>
    simp [copyPose,mode19,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner19,corner20,affine] <;> omega

private theorem run20 (n : Nat) : Chain opening (corner20 n) (groupRun g20 (n+1)) (corner21 n) := by
  apply run_chain g20 (n+1) block20 <;>
    simp [copyPose,mode20,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner20,corner21,affine] <;> omega

private theorem run21 (n : Nat) : Chain opening (corner21 n) (groupRun g21 (n+1)) (corner1 (n+1)) := by
  apply run_chain g21 (n+1) block21 <;>
    simp [copyPose,mode21,Mode.params,Mode.copies,Mode.delta,Mode.axes,trend,Trend.disp,
      moved,corner21,corner1,affine] <;> omega

def early : Plan := [g0,g1,g2,g3,g4,g5]
def late : Plan := [g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21]
theorem splitPlan : plan=early++late := rfl

private theorem inactive (g : Group) (l : Nat) (h : g.mode.copies l=0) : groupRun g l=[] := by
  simp [groupRun,h]

theorem early_chain (n : Nat) : Chain opening (corner1 n) (layer early (n+1)) (corner6 n) := by
  have off := inactive g0 (n+1) (by simp [mode0,Mode.copies])
  simpa only [layer,early,List.flatMap_cons,List.flatMap_nil,off,List.nil_append,List.append_nil] using
    ((run1 n).append <| (run2 n).append <| (run3 n).append <| (run4 n).append <| run5 n)

theorem late_chain (n : Nat) : Chain opening (corner6 n) (layer late (n+1)) (corner1 (n+1)) := by
  simpa only [layer,late,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    ((run6 n).append <| (run7 n).append <| (run8 n).append <| (run9 n).append <| (run10 n).append <| (run11 n).append <| (run12 n).append <| (run13 n).append <| (run14 n).append <| (run15 n).append <| (run16 n).append <| (run17 n).append <| (run18 n).append <| (run19 n).append <| (run20 n).append <| run21 n)

theorem seed_chain : Chain opening ⟨(0,0),.north⟩ (layer plan 0) (corner1 0) := by
  have eqn : layer plan 0=groupRun g0 0 := by decide +kernel
  rw [eqn]; exact seed

theorem full_chain (n : Nat) : Chain opening ⟨(0,0),.north⟩ (itinerary plan (n+1)) (corner1 n) := by
  induction n with
  | zero => simpa [itinerary,List.range_succ] using seed_chain
  | succ n ih =>
    rw [itinerary_succ,show layer plan (n+1)=layer early (n+1)++layer late (n+1) by
      simp only [splitPlan,layer,List.flatMap_append]]
    exact ih.append ((early_chain n).append (late_chain n))

theorem layer_split (n : Nat) : layer plan n=layer early n++layer late n := by
  simp only [splitPlan,layer,List.flatMap_append]

theorem seed_length : (layer plan 0).length=454 := by decide +kernel

theorem early_length (n : Nat) : (layer early (n+1)).length=84+32*n := by
  simp only [layer,early,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,run_length,
    mode0,len0,mode1,len1,mode2,len2,mode3,len3,mode4,len4,mode5,len5,Mode.copies]
  simp <;> omega

theorem late_length (n : Nat) : (layer late (n+1)).length=280+96*n := by
  simp only [layer,late,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,run_length,
    mode6,len6,mode7,len7,mode8,len8,mode9,len9,mode10,len10,mode11,len11,mode12,len12,mode13,len13,mode14,len14,mode15,len15,mode16,len16,mode17,len17,mode18,len18,mode19,len19,mode20,len20,mode21,len21,Mode.copies]
  simp <;> omega

end TurmiteLean.Highways.SquareCircuit.SquareRule
