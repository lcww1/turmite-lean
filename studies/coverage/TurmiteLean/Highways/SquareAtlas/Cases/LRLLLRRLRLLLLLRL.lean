import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRRLRLLLLLRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLLRRRLLRLLRR

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLLLRL
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def circuit : Circuit where
  opening := opening
  seed := g0
  early := LRLLLLRRRLLRLLRR.circuit.early
  late := LRLLLLRRRLLRLLRR.circuit.late
  north := ⟨⟨(-2,6),.north⟩,(-2,2)⟩
  south := ⟨⟨(0,-6),.south⟩,(2,-2)⟩
  entry := 360
  linear := 252
  quadratic := 64
  southOffset := 76
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 213).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 212).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,84,88,164,168,208,212] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<213 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLLLRL
