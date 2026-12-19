import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRLLRRLLRLRR
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRLLRRLLRLRR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-5,7),.north⟩,⟨(-1,7),.north⟩⟩,
  ⟨g2,⟨(-3,5),.north⟩,⟨(10,-1),.east⟩⟩,
  ⟨g3,⟨(12,1),.east⟩,⟨(12,-3),.east⟩⟩,
  ⟨g4,⟨(10,-1),.east⟩,⟨(4,-10),.south⟩⟩]

private def late : List Segment := [
  ⟨g5,⟨(6,-12),.south⟩,⟨(2,-12),.south⟩⟩,
  ⟨g6,⟨(4,-10),.south⟩,⟨(-8,1),.west⟩⟩,
  ⟨g7,⟨(-10,-1),.west⟩,⟨(-10,3),.west⟩⟩,
  ⟨g8,⟨(-8,1),.west⟩,⟨(-6,6),.north⟩⟩,
  ⟨g9,⟨(-6,6),.north⟩,⟨(-5,4),.east⟩⟩,
  ⟨g10,⟨(-7,6),.east⟩,⟨(-3,6),.east⟩⟩,
  ⟨g11,⟨(-5,4),.east⟩,⟨(11,2),.east⟩⟩,
  ⟨g12,⟨(11,2),.east⟩,⟨(9,1),.south⟩⟩,
  ⟨g13,⟨(11,3),.south⟩,⟨(11,-1),.south⟩⟩,
  ⟨g14,⟨(9,1),.south⟩,⟨(9,-11),.south⟩⟩,
  ⟨g15,⟨(9,-11),.south⟩,⟨(8,-9),.west⟩⟩,
  ⟨g16,⟨(10,-11),.west⟩,⟨(6,-11),.west⟩⟩,
  ⟨g17,⟨(8,-9),.west⟩,⟨(-9,-8),.west⟩⟩,
  ⟨g18,⟨(-9,-8),.west⟩,⟨(-7,-4),.east⟩⟩,
  ⟨g19,⟨(-9,-6),.east⟩,⟨(-9,-2),.east⟩⟩,
  ⟨g20,⟨(-7,-4),.east⟩,⟨(-5,7),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-3,5),.north⟩,(-2,2)⟩
  south := ⟨⟨(4,-10),.south⟩,(2,-2)⟩
  entry := 890
  linear := 412
  quadratic := 64
  southOffset := 114
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 237).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 236).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,156,160,164,204,212,236] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<237 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRLLRRLLRLRR
