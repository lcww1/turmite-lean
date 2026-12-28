import CheckCover
import B

namespace StripMotion.LLLLRLLL
open StripGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option Elab.async false

def law : Expansion.Law :=
  ⟨13974, 2676, 160, 17, 2, by decide, by decide, by decide⟩

theorem circuit : Square law witness where
  start := entrance
  virgin := by
    intro p h
    change plan.Exterior 5 p at h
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

theorem bounds : Frame plan witness.margin 22 := by
  change Frame plan 5 22
  constructor <;> decide

private theorem band0 : band.AreaRows s0 s17 0 8 :=
  band.rowsChecked s0 s17 0 8 (by decide +kernel)
private theorem band8 : band.AreaRows s0 s17 8 16 :=
  band.rowsChecked s0 s17 8 16 (by decide +kernel)
private theorem band16 : band.AreaRows s0 s17 16 24 :=
  band.rowsChecked s0 s17 16 24 (by decide +kernel)
private theorem band24 : band.AreaRows s0 s17 24 32 :=
  band.rowsChecked s0 s17 24 32 (by decide +kernel)
private theorem band32 : band.AreaRows s0 s17 32 40 :=
  band.rowsChecked s0 s17 32 40 (by decide +kernel)
private theorem band40 : band.AreaRows s0 s17 40 41 :=
  band.rowsChecked s0 s17 40 41 (by decide +kernel)

theorem coverage : Cover witness := by
  apply band.coverage s0 s17 witness rfl rfl rfl
  · intro z h
    change ¬ plan.Exterior 2 z at h
    change frame.Inside z
    simp only [Plan.Exterior,plan] at h
    simp only [frame,Panel.Inside]
    omega
  · exact band0.join band8
      |>.join band16
      |>.join band24
      |>.join band32
      |>.join band40

theorem samples (j : Nat) :
    (location word (13974 + j*(2676 + 160*j))).2 = 17 + 2*(j:Int) :=
  circuit.circuit.sample j

theorem exclusion : ¬ Highway word := circuit.exclude

theorem squared_radius : Expansion.Rate (fun t => radius word t * radius word t) 4 160 :=
  circuit.radius_rate (s:=2) rfl bounds (by decide)

theorem discoveries : Expansion.Rate (area word) 16 160 :=
  circuit.area_rate (s:=2) rfl bounds coverage

end StripMotion.LLLLRLLL
