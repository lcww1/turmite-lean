import TurmiteLean.Highways.SquareCircuit.Checkpoints
import TurmiteLean.Highways.SquareAtlas.Segments

/-! An expanding square is specified by a blank seed, a path to the opposite
corner, a return path, and the clock for its expanding double laps. -/
namespace TurmiteLean.Highways.SquareAtlas
open SquareCircuit PrefixCertificate

structure Circuit where
  opening : Word
  seed : Group
  early : List Segment
  late : List Segment
  north : Anchor
  south : Anchor
  entry : Nat
  linear : Nat
  quadratic : Nat
  southOffset : Nat
  southGrowth : Nat

def Circuit.plan (c : Circuit) : Plan := c.seed::(c.early.map Segment.group++c.late.map Segment.group)
def Circuit.northTime (c : Circuit) (n : Nat) := c.entry+c.linear*n+c.quadratic*n*n
def Circuit.southTime (c : Circuit) (n : Nat) := c.northTime n+c.southOffset+c.southGrowth*n

structure Valid (c : Circuit) : Prop where
  seedMode : c.seed.mode=.seed
  seedBlock : blockOK c.opening ⟨(0,0),.north⟩ c.seed.atoms c.north.base=true
  seedLength : c.seed.atoms.length=c.entry
  earlyPath : segmentsOK c.opening c.early c.north c.south=true
  latePath : segmentsOK c.opening c.late c.south c.north.next=true
  earlyLength : fixedCost c.early=c.southOffset
  earlyGrowth : growthCost c.early=c.southGrowth
  lapLength : fixedCost c.early+fixedCost c.late=c.linear+c.quadratic
  lapGrowth : growthCost c.early+growthCost c.late=c.quadratic+c.quadratic
  positive : 0<c.linear
  northDy : c.north.drift.2=2
  southDy : c.south.drift.2= -2
  horizontal : (c.north.drift.1= -2 ∧ c.south.drift.1=2) ∨ (c.north.drift.1=2 ∧ c.south.drift.1= -2)

private theorem inactive {w : Word} {ss : List Segment} {a b} (ok : segmentsOK w ss a b=true) :
    layer (ss.map Segment.group) 0=[] := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [segmentsOK,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨_,fit⟩,_⟩,tail⟩ := ok
    have h : s.group.mode.copies 0=0 := by
      cases hm : s.group.mode <;> simp_all [Segment.compatible,Mode.copies]
    change groupRun s.group 0++layer (ss.map Segment.group) 0=[]
    rw [ih tail]; simp [groupRun,h]

private theorem seed_layer {c : Circuit} (s : Valid c) : layer c.plan 0=groupRun c.seed 0 := by
  simp only [Circuit.plan,layer,List.flatMap_cons,List.flatMap_append]
  change _++(layer (c.early.map _) 0++layer (c.late.map _) 0)=_
  simp [inactive s.earlyPath,inactive s.latePath]

theorem layer_succ {c : Circuit} (s : Valid c) (n : Nat) :
    layer c.plan (n+1)=layer (c.early.map Segment.group) (n+1)++layer (c.late.map Segment.group) (n+1) := by
  simp [Circuit.plan,layer,groupRun,s.seedMode,Mode.copies]

private theorem seed_chain {c : Circuit} (s : Valid c) :
    Chain c.opening ⟨(0,0),.north⟩ (layer c.plan 0) (c.north.atStage 0) := by
  rw [seed_layer s]
  apply run_chain _ 0 s.seedBlock <;>
    simp [copyPose,s.seedMode,Mode.params,Mode.copies,Mode.delta,Mode.axes,Trend.disp,moved,Anchor.atStage]

theorem full_chain {c : Circuit} (s : Valid c) (n : Nat) :
    Chain c.opening ⟨(0,0),.north⟩ (itinerary c.plan (n+1)) (c.north.atStage n) := by
  induction n with
  | zero => simpa [itinerary,List.range_succ] using seed_chain s
  | succ n ih =>
    rw [itinerary_succ,layer_succ s]
    simpa only [Anchor.next_at] using ih.append ((segments_chain s.earlyPath n).append (segments_chain s.latePath n))

theorem elapsed {c : Circuit} (s : Valid c) (n : Nat) : (itinerary c.plan (n+1)).length=c.northTime n := by
  induction n with
  | zero => simp [itinerary,List.range_succ,seed_layer s,run_length,s.seedMode,Mode.copies,Circuit.northTime,s.seedLength]
  | succ n ih =>
    rw [itinerary_succ,List.length_append,ih,layer_succ s,List.length_append,segments_length,segments_length]
    have grow := congrArg (· * n) s.lapGrowth
    simp only [Nat.add_mul] at grow
    have base := s.lapLength
    simp only [Circuit.northTime,Nat.mul_succ,Nat.add_mul]; omega

structure Certified (c : Circuit) : Prop extends Valid c where
  ordered : Ordered c.plan
  ledgers : ∀ z, Good (book (lanes c.plan) (grid z)) c.opening.turns.length

theorem north_checkpoint {c : Circuit} (s : Certified c) (n : Nat) :
    (⟨(sample c.opening (c.northTime n)).cell,(sample c.opening (c.northTime n)).heading⟩ : Pose)=c.north.atStage n ∧
    (sample c.opening (c.northTime n)).peak≤c.opening.turns.length := by
  simpa only [elapsed s.toValid] using replay_checkpoint s.ordered s.ledgers (n:=n+1) (ys:=[]) (by simp) (full_chain s.toValid n)

theorem south_checkpoint {c : Circuit} (s : Certified c) (n : Nat) :
    (⟨(sample c.opening (c.southTime n)).cell,(sample c.opening (c.southTime n)).heading⟩ : Pose)=c.south.atStage n := by
  have h := replay_checkpoint s.ordered s.ledgers (ys:=layer (c.late.map _) (n+1)) (n:=n+2)
    (by rw [itinerary_succ,layer_succ s.toValid,List.append_assoc])
    ((full_chain s.toValid n).append (segments_chain s.earlyPath n))
  simpa only [List.length_append,elapsed s.toValid,segments_length,s.earlyLength,s.earlyGrowth,
    Circuit.southTime,Nat.add_assoc] using h.1

theorem north_ge {c : Circuit} (s : Valid c) (n : Nat) : n≤c.northTime n := by
  have := Nat.mul_le_mul_right n (show 1≤c.linear from s.positive)
  simp only [Nat.one_mul] at this; unfold Circuit.northTime; omega

theorem global_bound {c : Circuit} (s : Certified c) (t : Nat) : (sample c.opening t).peak≤c.opening.turns.length :=
  Nat.le_trans (sample_peak_mono c.opening (north_ge s.toValid t)) (north_checkpoint s t).2

end TurmiteLean.Highways.SquareAtlas
