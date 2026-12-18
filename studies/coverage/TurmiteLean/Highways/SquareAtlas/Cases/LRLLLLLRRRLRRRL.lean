import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLLLRRRLRRRL
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLLLRRRLRRRL
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-3,5),.north⟩,⟨(-2,3),.east⟩⟩,
  ⟨g2,⟨(-4,5),.east⟩,⟨(0,5),.east⟩⟩,
  ⟨g3,⟨(-2,3),.east⟩,⟨(5,0),.east⟩⟩,
  ⟨g4,⟨(7,2),.east⟩,⟨(7,-2),.east⟩⟩,
  ⟨g5,⟨(5,0),.east⟩,⟨(3,-5),.south⟩⟩]

private def late : List Segment := [
  ⟨g6,⟨(3,-5),.south⟩,⟨(-1,-3),.north⟩⟩,
  ⟨g7,⟨(1,-5),.north⟩,⟨(-3,-5),.north⟩⟩,
  ⟨g8,⟨(-1,-3),.north⟩,⟨(-6,-3),.west⟩⟩,
  ⟨g9,⟨(-6,-3),.west⟩,⟨(-4,-2),.north⟩⟩,
  ⟨g10,⟨(-6,-4),.north⟩,⟨(-6,0),.north⟩⟩,
  ⟨g11,⟨(-4,-2),.north⟩,⟨(-2,6),.north⟩⟩,
  ⟨g12,⟨(-4,8),.north⟩,⟨(0,8),.north⟩⟩,
  ⟨g13,⟨(-2,6),.north⟩,⟨(6,3),.east⟩⟩,
  ⟨g14,⟨(6,3),.east⟩,⟨(4,2),.south⟩⟩,
  ⟨g15,⟨(6,4),.south⟩,⟨(6,0),.south⟩⟩,
  ⟨g16,⟨(4,2),.south⟩,⟨(0,-6),.south⟩⟩,
  ⟨g17,⟨(0,-6),.south⟩,⟨(0,-4),.north⟩⟩,
  ⟨g18,⟨(2,-6),.north⟩,⟨(-2,-6),.north⟩⟩,
  ⟨g19,⟨(0,-4),.north⟩,⟨(-7,-2),.west⟩⟩,
  ⟨g20,⟨(-9,-4),.west⟩,⟨(-9,0),.west⟩⟩,
  ⟨g21,⟨(-7,-2),.west⟩,⟨(-5,7),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-3,5),.north⟩,(-2,2)⟩
  south := ⟨⟨(3,-5),.south⟩,(2,-2)⟩
  entry := 246
  linear := 220
  quadratic := 64
  southOffset := 56
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 157).count (0,0)=15 ∧
    (PrefixCertificate.sample opening 156).peak<15 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,80,84,92,104,124,156] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<157 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLLLRRRLRRRL
