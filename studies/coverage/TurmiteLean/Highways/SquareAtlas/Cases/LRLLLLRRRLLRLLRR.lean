import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLLRRRLLRLLRR
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLLRRRLLRLLRR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-2,6),.north⟩,⟨(-1,4),.east⟩⟩,
  ⟨g2,⟨(-3,6),.east⟩,⟨(1,6),.east⟩⟩,
  ⟨g3,⟨(-1,4),.east⟩,⟨(6,3),.east⟩⟩,
  ⟨g4,⟨(6,3),.east⟩,⟨(4,2),.south⟩⟩,
  ⟨g5,⟨(6,4),.south⟩,⟨(6,0),.south⟩⟩,
  ⟨g6,⟨(4,2),.south⟩,⟨(0,-6),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(2,-8),.south⟩,⟨(-2,-8),.south⟩⟩,
  ⟨g8,⟨(0,-6),.south⟩,⟨(-5,-4),.west⟩⟩,
  ⟨g9,⟨(-5,-4),.west⟩,⟨(-3,0),.east⟩⟩,
  ⟨g10,⟨(-5,-2),.east⟩,⟨(-5,2),.east⟩⟩,
  ⟨g11,⟨(-3,0),.east⟩,⟨(-1,7),.north⟩⟩,
  ⟨g12,⟨(-3,9),.north⟩,⟨(1,9),.north⟩⟩,
  ⟨g13,⟨(-1,7),.north⟩,⟨(7,2),.east⟩⟩,
  ⟨g14,⟨(9,4),.east⟩,⟨(9,0),.east⟩⟩,
  ⟨g15,⟨(7,2),.east⟩,⟨(5,-7),.south⟩⟩,
  ⟨g16,⟨(5,-7),.south⟩,⟨(4,-5),.west⟩⟩,
  ⟨g17,⟨(6,-7),.west⟩,⟨(2,-7),.west⟩⟩,
  ⟨g18,⟨(4,-5),.west⟩,⟨(-6,3),.west⟩⟩,
  ⟨g19,⟨(-8,1),.west⟩,⟨(-8,5),.west⟩⟩,
  ⟨g20,⟨(-6,3),.west⟩,⟨(-4,8),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-2,6),.north⟩,(-2,2)⟩
  south := ⟨⟨(0,-6),.south⟩,(2,-2)⟩
  entry := 352
  linear := 252
  quadratic := 64
  southOffset := 76
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 217).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 216).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,76,80,84,160,164,176,188,216] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<217 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLLRRRLLRLLRR
