import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRRLLRLLLRLL
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRLLRLLLRLL
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(0,4),.north⟩,⟨(2,2),.south⟩⟩,
  ⟨g2,⟨(0,4),.south⟩,⟨(4,4),.south⟩⟩,
  ⟨g3,⟨(2,2),.south⟩,⟨(7,2),.east⟩⟩,
  ⟨g4,⟨(7,2),.east⟩,⟨(5,1),.south⟩⟩,
  ⟨g5,⟨(7,3),.south⟩,⟨(7,-1),.south⟩⟩,
  ⟨g6,⟨(5,1),.south⟩,⟨(0,-6),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(2,-8),.south⟩,⟨(-2,-8),.south⟩⟩,
  ⟨g8,⟨(0,-6),.south⟩,⟨(-5,-4),.west⟩⟩,
  ⟨g9,⟨(-5,-4),.west⟩,⟨(-3,-3),.north⟩⟩,
  ⟨g10,⟨(-5,-5),.north⟩,⟨(-5,-1),.north⟩⟩,
  ⟨g11,⟨(-3,-3),.north⟩,⟨(-3,5),.north⟩⟩,
  ⟨g12,⟨(-3,5),.north⟩,⟨(1,3),.south⟩⟩,
  ⟨g13,⟨(-1,5),.south⟩,⟨(3,5),.south⟩⟩,
  ⟨g14,⟨(1,3),.south⟩,⟨(8,1),.east⟩⟩,
  ⟨g15,⟨(10,3),.east⟩,⟨(10,-1),.east⟩⟩,
  ⟨g16,⟨(8,1),.east⟩,⟨(5,-7),.south⟩⟩,
  ⟨g17,⟨(5,-7),.south⟩,⟨(4,-5),.west⟩⟩,
  ⟨g18,⟨(6,-7),.west⟩,⟨(2,-7),.west⟩⟩,
  ⟨g19,⟨(4,-5),.west⟩,⟨(-6,-3),.west⟩⟩,
  ⟨g20,⟨(-8,-5),.west⟩,⟨(-8,-1),.west⟩⟩,
  ⟨g21,⟨(-6,-3),.west⟩,⟨(-2,6),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(0,4),.north⟩,(-2,2)⟩
  south := ⟨⟨(0,-6),.south⟩,(2,-2)⟩
  entry := 308
  linear := 236
  quadratic := 64
  southOffset := 64
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 181).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 180).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,80,84,96,116,120,180] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<181 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRLLRLLLRLL
