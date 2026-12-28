import Velocity
import TurmiteLean.Highways.Memory.Criterion
import TurmiteLean.Highways.LRLLLRRLRLL

/-! Apply the velocity theorem to the existing Atlas conventions and
to one translating and one expanding family of literal words. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Filter Topology

theorem atlas_iff (w : Word) :
    Sublinear w blank ↔ ¬ TranslatedTail (fun t => (orbit w t).cell) := by
  rw [blank_iff,← Memory.translatedTail_iff]
  have pe : (fun t => (orbit w t).cell) = pos w blank := by
    funext t
    simp only [pos,walk_blank]
  rw [pe]

theorem memory_iff_zero {w : Word} {s : State}
    (both : Mixed w) (valid : Valid w s) (paint : Painted s) :
    (¬ BoundedMemory w s) ↔ Tendsto (average w s) atTop (𝓝 (0,0)) := by
  rw [zero_iff valid paint,highway_iff_memory both valid paint]

theorem square_velocity :
    Tendsto (average SquareCircuit.SquareRule.literal blank) atTop (𝓝 (0,0)) :=
  sublinear_velocity ((atlas_iff _).mpr LRLLLRRLRLL.literal_no_highway)

theorem square_suffix (suffix : List Rotor) :
    Sublinear (GrowingStrips.extendWord SquareCircuit.SquareRule.opening suffix) blank :=
  (atlas_iff _).mpr (LRLLLRRLRLL.suffix_no_highway suffix)

def diagonal : PrefixCertificate.Pattern :=
  ⟨⟨[.left,.left,.right,.left,.left,.right],by decide⟩,55,18,(-1,-1)⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 65536 in
theorem diagonal_checked : PrefixCertificate.Checked diagonal := by decide +kernel

theorem checked_translates {a : PrefixCertificate.Pattern}
    (h : PrefixCertificate.Checked a) (suffix : List Rotor) :
    Translates (a.word suffix) blank a.start a.period a.drift := by
  intro t ht
  have eq := congrArg Reading.cell (PrefixCertificate.one_period h suffix ht)
  change (orbit (a.word suffix) (t+a.period)).cell =
    PrefixCertificate.shift a.drift 1 (orbit (a.word suffix) t).cell at eq
  unfold pos
  rw [walk_blank,walk_blank,eq]
  simp only [PrefixCertificate.shift,Memory.shift,Int.natCast_one,one_mul]

theorem diagonal_period (suffix : List Rotor) :
    Translates (diagonal.word suffix) blank 55 18 (-1,-1) :=
  checked_translates diagonal_checked suffix

theorem diagonal_velocity (suffix : List Rotor) :
    Tendsto (average (diagonal.word suffix) blank) atTop (𝓝 ((-1:ℝ)/18,(-1:ℝ)/18)) ∧
    Tendsto (rate (diagonal.word suffix) blank) atTop (𝓝 ((1:ℝ)/18)) := by
  have h := highway_limits (by decide : 0 < 18) (diagonal_period suffix)
  norm_num [vector,size] at h ⊢
  exact h

end TurmiteLean.Highways.Velocity
