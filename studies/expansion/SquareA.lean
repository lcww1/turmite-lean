import CheckCover
import A

namespace StripMotion.LLLLLRLL
open StripGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option Elab.async false

def law : Expansion.Law :=
  ⟨11882, 2780, 192, 15, 2, by decide, by decide, by decide⟩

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

theorem bounds : Frame plan witness.margin 20 := by
  change Frame plan 5 20
  constructor <;> decide

private theorem band0 : band.AreaRows s0 s17 0 8 :=
  band.rowsChecked s0 s17 0 8 (by decide +kernel)
private theorem band8 : band.AreaRows s0 s17 8 16 :=
  band.rowsChecked s0 s17 8 16 (by decide +kernel)
private theorem band16 : band.AreaRows s0 s17 16 24 :=
  band.rowsChecked s0 s17 16 24 (by decide +kernel)
private theorem band24 : band.AreaRows s0 s17 24 32 :=
  band.rowsChecked s0 s17 24 32 (by decide +kernel)
private theorem band32 : band.AreaRows s0 s17 32 37 :=
  band.rowsChecked s0 s17 32 37 (by decide +kernel)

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

theorem samples (j : Nat) :
    (location word (11882 + j*(2780 + 192*j))).2 = 15 + 2*(j:Int) :=
  circuit.circuit.sample j

theorem exclusion : ¬ Highway word := circuit.exclude

theorem squared_radius : Expansion.Rate (fun t => radius word t * radius word t) 4 192 :=
  circuit.radius_rate (s:=2) rfl bounds (by decide)

theorem discoveries : Expansion.Rate (area word) 16 192 :=
  circuit.area_rate (s:=2) rfl bounds coverage

end StripMotion.LLLLLRLL
