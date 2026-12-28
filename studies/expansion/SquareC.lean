import CheckCover
import C

namespace StripMotion.LRRRLLLR
open StripGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option Elab.async false

def law : Expansion.Law :=
  ⟨448386, 1114, 8, 69, 1, by decide, by decide, by decide⟩

theorem circuit : Square law witness where
  start := entrance
  virgin := by
    intro p h
    change plan.Exterior 8 p at h
    change frame.decode s0.code p=0
    have out : ¬frame.Inside p := by
      simp only [Plan.Exterior,plan] at h
      simp only [frame,Panel.Inside]
      omega
    simp only [Panel.decode,ite_eq_right out]
  zero := rfl
  cost := by
    intro n
    change duration n n = _
    unfold duration Expansion.Law.cost
    simp only [law]
    omega
  north := rfl
  origin := rfl
  step := rfl

theorem bounds : Frame plan witness.margin 71 := by
  change Frame plan 8 71
  constructor <;> decide

private theorem band0 : band.AreaRows s0 s9 0 8 :=
  band.rowsChecked s0 s9 0 8 (by decide +kernel)
private theorem band8 : band.AreaRows s0 s9 8 16 :=
  band.rowsChecked s0 s9 8 16 (by decide +kernel)
private theorem band16 : band.AreaRows s0 s9 16 24 :=
  band.rowsChecked s0 s9 16 24 (by decide +kernel)
private theorem band24 : band.AreaRows s0 s9 24 32 :=
  band.rowsChecked s0 s9 24 32 (by decide +kernel)
private theorem band32 : band.AreaRows s0 s9 32 40 :=
  band.rowsChecked s0 s9 32 40 (by decide +kernel)
private theorem band40 : band.AreaRows s0 s9 40 48 :=
  band.rowsChecked s0 s9 40 48 (by decide +kernel)
private theorem band48 : band.AreaRows s0 s9 48 56 :=
  band.rowsChecked s0 s9 48 56 (by decide +kernel)
private theorem band56 : band.AreaRows s0 s9 56 64 :=
  band.rowsChecked s0 s9 56 64 (by decide +kernel)
private theorem band64 : band.AreaRows s0 s9 64 72 :=
  band.rowsChecked s0 s9 64 72 (by decide +kernel)
private theorem band72 : band.AreaRows s0 s9 72 80 :=
  band.rowsChecked s0 s9 72 80 (by decide +kernel)
private theorem band80 : band.AreaRows s0 s9 80 88 :=
  band.rowsChecked s0 s9 80 88 (by decide +kernel)
private theorem band88 : band.AreaRows s0 s9 88 96 :=
  band.rowsChecked s0 s9 88 96 (by decide +kernel)
private theorem band96 : band.AreaRows s0 s9 96 104 :=
  band.rowsChecked s0 s9 96 104 (by decide +kernel)
private theorem band104 : band.AreaRows s0 s9 104 112 :=
  band.rowsChecked s0 s9 104 112 (by decide +kernel)
private theorem band112 : band.AreaRows s0 s9 112 120 :=
  band.rowsChecked s0 s9 112 120 (by decide +kernel)
private theorem band120 : band.AreaRows s0 s9 120 128 :=
  band.rowsChecked s0 s9 120 128 (by decide +kernel)
private theorem band128 : band.AreaRows s0 s9 128 136 :=
  band.rowsChecked s0 s9 128 136 (by decide +kernel)
private theorem band136 : band.AreaRows s0 s9 136 138 :=
  band.rowsChecked s0 s9 136 138 (by decide +kernel)

theorem coverage : Cover witness := by
  apply band.coverage s0 s9 witness rfl rfl rfl
  · intro z h
    change ¬ plan.Exterior 1 z at h
    change frame.Inside z
    simp only [Plan.Exterior,plan] at h
    simp only [frame,Panel.Inside]
    omega
  · exact band0.join band8
      |>.join band16
      |>.join band24
      |>.join band32
      |>.join band40
      |>.join band48
      |>.join band56
      |>.join band64
      |>.join band72
      |>.join band80
      |>.join band88
      |>.join band96
      |>.join band104
      |>.join band112
      |>.join band120
      |>.join band128
      |>.join band136

theorem samples (j : Nat) :
    (location word (448386 + j*(1114 + 8*j))).2 = 69 + 1*(j:Int) :=
  circuit.circuit.sample j

theorem exclusion : ¬ Highway word := circuit.exclude

theorem squared_radius : Expansion.Rate (fun t => radius word t * radius word t) 1 8 :=
  circuit.radius_rate (s:=1) rfl bounds (by decide)

theorem discoveries : Expansion.Rate (area word) 4 8 :=
  circuit.area_rate (s:=1) rfl bounds coverage

end StripMotion.LRRRLLLR
