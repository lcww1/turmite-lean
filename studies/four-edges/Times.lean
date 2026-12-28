import Schedule

namespace TurmiteLean.Highways.Islands.Edge
open StripMotion (Checked)

theorem Lap.part {f : Lap} (e : f.Evidence) {c : StripMotion.Corner} {t n : Nat}
    (leg : f.Leg (.fixed c) t n) (lo : f.start≤t) (hi : t+n≤f.stop)
    (k : Nat) (le : k≤n) :
    Checked f.p f.Need move c (state t) c (state (t+k)) (fun _ _ => k) := by
  have h := Lap.validLeg (f:=f) (t:=t) (n:=k) (q:=.fixed c) e
    ⟨fun i lt => leg.1 i (by omega),trivial⟩ lo (by omega)
  simpa [StripMotion.Section.extra,StripMotion.Section.first,StripMotion.Section.last] using h

/-- Four finite measurements of the reference lap and the earlier box.
These serve only for the exact timetable. -/
structure Measurements : Prop where
  east : Lap.Peak .east proposal.start 99998365041 proposal.stop 49429
  north : Lap.Peak .north proposal.start 99998599394 proposal.stop 49419
  west : Lap.Peak .west proposal.start 99998760589 proposal.stop 49443
  south : Lap.Peak .south proposal.start 99998997638 proposal.stop 49417

def Sole (h : Side) (j t : Nat) (r : Int) : Prop :=
  proposal.clock j ≤ t ∧ t < proposal.clock (j+1) ∧
  level h (Z t)=r ∧ RecordAt h t ∧
  ∀ i, proposal.clock j≤i → i<proposal.clock (j+1) → RecordAt h i → i=t

theorem scheduled (e : proposal.Evidence)
    {t : Nat} {c : StripMotion.Corner} {D : StripMotion.Duration} {r : Int} {h : Side}
    (q : Checked proposal.p proposal.Need move SE (state proposal.start) c (state t) D)
    (observed : Lap.Peak h proposal.start t proposal.stop r)
    (face : Lap.Face h c) (base : proposal.start+D 0 0=t) (a b : Nat)
    (duration : ∀ j, D j j=a+b*j) (l : a<790930) (m : b≤16) (j : Nat) :
    Sole h j (proposal.clock j+(a+b*j)) (r+j) := by
  have inside (k : Nat) : proposal.clock k+D k k < proposal.clock (k+1) := by
    rw [duration,Lap.tick]
    change _ < proposal.clock k +
      ((1*205877 + (k+1)*4 + 1*189497 + (k+1)*4) +
      (1*189629 + (k+1)*4 + 1*205909 + (k+1)*4 + 1*2))
    have := Nat.mul_le_mul_right k m
    omega
  rw [←duration]
  exact ⟨by omega,inside j,Lap.record_law e face observed base q inside j⟩

variable (hit : finiteTest) (obs : Measurements) (j : Nat)
include hit obs

theorem east_time : Sole .east j (proposal.clock j+(115862+0*j)) (49429+j) := by
  have e := toEvidence (f:=proposal) hit
  have q0 := Lap.part e e.first (by decide) (by decide) 115862 (by decide)
  refine scheduled e q0 obs.east rfl rfl 115862 0 ?_ (by decide) (by decide) j
  intro i
  simp

theorem north_time : Sole .north j (proposal.clock j+(350215+4*j)) (49419+j) := by
  have e := toEvidence (f:=proposal) hit
  have q0 := Lap.validLeg e e.first (by decide) (by decide)
  have q1 := Lap.validLeg e e.east (by decide) (by decide)
  have q2 := Lap.part e e.second (by decide) (by decide) 144334 (by decide)
  refine scheduled e ((q0.seq q1).seq q2) obs.north rfl rfl 350215 4 ?_ (by decide) (by decide) j
  intro i
  simp [StripMotion.Section.extra,proposal] <;> omega

theorem west_time : Sole .west j (proposal.clock j+(511410+8*j)) (49443+j) := by
  have e := toEvidence (f:=proposal) hit
  have q0 := Lap.validLeg e e.first (by decide) (by decide)
  have q1 := Lap.validLeg e e.east (by decide) (by decide)
  have q2 := Lap.validLeg e e.second (by decide) (by decide)
  have q3 := Lap.validLeg e e.north (by decide) (by decide)
  have q4 := Lap.part e e.third (by decide) (by decide) 116028 (by decide)
  refine scheduled e ((((q0.seq q1).seq q2).seq q3).seq q4) obs.west rfl rfl 511410 8 ?_ (by decide) (by decide) j
  intro i
  simp [StripMotion.Section.extra,proposal] <;> omega

theorem south_time : Sole .south j (proposal.clock j+(748459+12*j)) (49417+j) := by
  have e := toEvidence (f:=proposal) hit
  have q0 := Lap.validLeg e e.first (by decide) (by decide)
  have q1 := Lap.validLeg e e.east (by decide) (by decide)
  have q2 := Lap.validLeg e e.second (by decide) (by decide)
  have q3 := Lap.validLeg e e.north (by decide) (by decide)
  have q4 := Lap.validLeg e e.third (by decide) (by decide)
  have q5 := Lap.validLeg e e.west (by decide) (by decide)
  have q6 := Lap.part e e.fourth (by decide) (by decide) 163444 (by decide)
  refine scheduled e ((((((q0.seq q1).seq q2).seq q3).seq q4).seq q5).seq q6) obs.south rfl rfl 748459 12 ?_ (by decide) (by decide) j
  intro i
  simp [StripMotion.Section.extra,proposal] <;> omega

theorem timetable :
    Sole .east j (proposal.clock j+(115862+0*j)) (49429+j) ∧
    Sole .north j (proposal.clock j+(350215+4*j)) (49419+j) ∧
    Sole .west j (proposal.clock j+(511410+8*j)) (49443+j) ∧
    Sole .south j (proposal.clock j+(748459+12*j)) (49417+j) :=
  ⟨east_time hit obs j,north_time hit obs j,west_time hit obs j,south_time hit obs j⟩

end TurmiteLean.Highways.Islands.Edge
