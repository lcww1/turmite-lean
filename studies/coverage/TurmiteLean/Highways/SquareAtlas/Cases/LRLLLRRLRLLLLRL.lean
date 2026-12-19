import TurmiteLean.Highways.SquareAtlas.Checks.LRLLLRRLRLLLLRL
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLLRL
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-3,5),.north⟩,⟨(-2,3),.east⟩⟩,
  ⟨g2,⟨(-4,5),.east⟩,⟨(0,5),.east⟩⟩,
  ⟨g3,⟨(-2,3),.east⟩,⟨(6,3),.east⟩⟩,
  ⟨g4,⟨(6,3),.east⟩,⟨(4,2),.south⟩⟩,
  ⟨g5,⟨(6,4),.south⟩,⟨(6,0),.south⟩⟩,
  ⟨g6,⟨(4,2),.south⟩,⟨(0,-6),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(0,-6),.south⟩,⟨(0,-4),.north⟩⟩,
  ⟨g8,⟨(2,-6),.north⟩,⟨(-2,-6),.north⟩⟩,
  ⟨g9,⟨(0,-4),.north⟩,⟨(-7,-2),.west⟩⟩,
  ⟨g10,⟨(-9,-4),.west⟩,⟨(-9,0),.west⟩⟩,
  ⟨g11,⟨(-7,-2),.west⟩,⟨(-2,6),.north⟩⟩,
  ⟨g12,⟨(-4,8),.north⟩,⟨(0,8),.north⟩⟩,
  ⟨g13,⟨(-2,6),.north⟩,⟨(7,2),.east⟩⟩,
  ⟨g14,⟨(9,4),.east⟩,⟨(9,0),.east⟩⟩,
  ⟨g15,⟨(7,2),.east⟩,⟨(5,-7),.south⟩⟩,
  ⟨g16,⟨(5,-7),.south⟩,⟨(1,-5),.north⟩⟩,
  ⟨g17,⟨(3,-7),.north⟩,⟨(-1,-7),.north⟩⟩,
  ⟨g18,⟨(1,-5),.north⟩,⟨(-8,-5),.west⟩⟩,
  ⟨g19,⟨(-8,-5),.west⟩,⟨(-6,-4),.north⟩⟩,
  ⟨g20,⟨(-8,-6),.north⟩,⟨(-8,-2),.north⟩⟩,
  ⟨g21,⟨(-6,-4),.north⟩,⟨(-5,7),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-3,5),.north⟩,(-2,2)⟩
  south := ⟨⟨(0,-6),.south⟩,(2,-2)⟩
  entry := 346
  linear := 268
  quadratic := 64
  southOffset := 82
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 177).count (0,0)=15 ∧
    (PrefixCertificate.sample opening 176).peak<15 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,84,88,164,168,176] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<177 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLLRL
