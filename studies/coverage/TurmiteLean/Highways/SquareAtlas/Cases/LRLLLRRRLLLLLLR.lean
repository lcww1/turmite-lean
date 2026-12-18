import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRRRLLLLLLR
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRRLLLLLLLR

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def circuit : Circuit where
  opening := opening
  seed := g0
  early := LRLLLRRRLLLLLLLR.circuit.early
  late := LRLLLRRRLLLLLLLR.circuit.late
  north := ⟨⟨(-5,7),.north⟩,(-2,2)⟩
  south := ⟨⟨(1,-9),.south⟩,(2,-2)⟩
  entry := 742
  linear := 380
  quadratic := 64
  southOffset := 116
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 189).count (0,0)=15 ∧
    (PrefixCertificate.sample opening 188).peak<15 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,80,156,176,180,188] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<189 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLR
