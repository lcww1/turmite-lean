import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLLLRRRLRRRRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLLLRRRLRRRL

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLLLRRRLRRRRL
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def circuit : Circuit where
  opening := opening
  seed := g0
  early := LRLLLLLRRRLRRRL.circuit.early
  late := LRLLLLLRRRLRRRL.circuit.late
  north := ⟨⟨(-3,5),.north⟩,(-2,2)⟩
  south := ⟨⟨(3,-5),.south⟩,(2,-2)⟩
  entry := 250
  linear := 220
  quadratic := 64
  southOffset := 56
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 161).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 160).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,80,84,92,104,124,156,160] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<161 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLLLRRRLRRRRL
