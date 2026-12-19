import TurmiteLean.Highways.LLRLL.Checks
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Two clockwise laps per stage with eight growing side segments. -/
namespace TurmiteLean.Highways.LLRLL
open SquareCircuit SquareAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-4,8),.north⟩,⟨(6,6),.south⟩⟩,
  ⟨g2,⟨(4,8),.south⟩,⟨(8,8),.south⟩⟩,
  ⟨g3,⟨(6,6),.south⟩,⟨(11,6),.east⟩⟩,
  ⟨g4,⟨(11,6),.east⟩,⟨(9,4),.west⟩⟩,
  ⟨g5,⟨(11,6),.west⟩,⟨(11,2),.west⟩⟩,
  ⟨g6,⟨(9,4),.west⟩,⟨(4,-10),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(6,-12),.south⟩,⟨(2,-12),.south⟩⟩,
  ⟨g8,⟨(4,-10),.south⟩,⟨(-9,-8),.west⟩⟩,
  ⟨g9,⟨(-9,-8),.west⟩,⟨(-7,-7),.north⟩⟩,
  ⟨g10,⟨(-9,-9),.north⟩,⟨(-9,-5),.north⟩⟩,
  ⟨g11,⟨(-7,-7),.north⟩,⟨(-7,9),.north⟩⟩,
  ⟨g12,⟨(-7,9),.north⟩,⟨(5,7),.south⟩⟩,
  ⟨g13,⟨(3,9),.south⟩,⟨(7,9),.south⟩⟩,
  ⟨g14,⟨(5,7),.south⟩,⟨(12,7),.east⟩⟩,
  ⟨g15,⟨(12,7),.east⟩,⟨(10,5),.west⟩⟩,
  ⟨g16,⟨(12,7),.west⟩,⟨(12,3),.west⟩⟩,
  ⟨g17,⟨(10,5),.west⟩,⟨(9,-11),.south⟩⟩,
  ⟨g18,⟨(9,-11),.south⟩,⟨(8,-9),.west⟩⟩,
  ⟨g19,⟨(10,-11),.west⟩,⟨(6,-11),.west⟩⟩,
  ⟨g20,⟨(8,-9),.west⟩,⟨(-10,-7),.west⟩⟩,
  ⟨g21,⟨(-12,-9),.west⟩,⟨(-12,-5),.west⟩⟩,
  ⟨g22,⟨(-10,-7),.west⟩,⟨(-6,10),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-4,8),.north⟩,(-2,2)⟩
  south := ⟨⟨(4,-10),.south⟩,(2,-2)⟩
  entry := 2108
  linear := 740
  quadratic := 96
  southOffset := 188
  southGrowth := 48

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers


end TurmiteLean.Highways.LLRLL
