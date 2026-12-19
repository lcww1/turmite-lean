import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRRRLLLLLLLR
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLLR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-5,7),.north⟩,⟨(-3,5),.south⟩⟩,
  ⟨g2,⟨(-5,7),.south⟩,⟨(-1,7),.south⟩⟩,
  ⟨g3,⟨(-3,5),.south⟩,⟨(7,2),.east⟩⟩,
  ⟨g4,⟨(7,2),.east⟩,⟨(5,-2),.west⟩⟩,
  ⟨g5,⟨(7,0),.west⟩,⟨(7,-4),.west⟩⟩,
  ⟨g6,⟨(5,-2),.west⟩,⟨(1,-9),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(3,-11),.south⟩,⟨(-1,-11),.south⟩⟩,
  ⟨g8,⟨(1,-9),.south⟩,⟨(-8,-1),.west⟩⟩,
  ⟨g9,⟨(-10,-3),.west⟩,⟨(-10,1),.west⟩⟩,
  ⟨g10,⟨(-8,-1),.west⟩,⟨(0,8),.north⟩⟩,
  ⟨g11,⟨(-2,10),.north⟩,⟨(2,10),.north⟩⟩,
  ⟨g12,⟨(0,8),.north⟩,⟨(8,5),.east⟩⟩,
  ⟨g13,⟨(8,5),.east⟩,⟨(6,-1),.west⟩⟩,
  ⟨g14,⟨(8,1),.west⟩,⟨(8,-3),.west⟩⟩,
  ⟨g15,⟨(6,-1),.west⟩,⟨(6,-10),.south⟩⟩,
  ⟨g16,⟨(6,-10),.south⟩,⟨(5,-8),.west⟩⟩,
  ⟨g17,⟨(7,-10),.west⟩,⟨(3,-10),.west⟩⟩,
  ⟨g18,⟨(5,-8),.west⟩,⟨(-9,-8),.west⟩⟩,
  ⟨g19,⟨(-9,-8),.west⟩,⟨(-7,-6),.east⟩⟩,
  ⟨g20,⟨(-9,-8),.east⟩,⟨(-9,-4),.east⟩⟩,
  ⟨g21,⟨(-7,-6),.east⟩,⟨(-7,9),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-5,7),.north⟩,(-2,2)⟩
  south := ⟨⟨(1,-9),.south⟩,(2,-2)⟩
  entry := 754
  linear := 380
  quadratic := 64
  southOffset := 116
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 201).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 200).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,80,156,176,180,188,200] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<201 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRRLLLLLLLR
