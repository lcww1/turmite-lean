import TurmiteLean.Highways.SquareAtlas.Checks.LRRLRLRRRLRRLLLR
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRRLRLRRRLRRLLLR
open SquareCircuit

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(4,4),.north⟩,⟨(-2,3),.west⟩⟩,
  ⟨g2,⟨(0,5),.west⟩,⟨(-4,5),.west⟩⟩,
  ⟨g3,⟨(-2,3),.west⟩,⟨(-4,4),.north⟩⟩,
  ⟨g4,⟨(-4,4),.north⟩,⟨(-4,2),.south⟩⟩,
  ⟨g5,⟨(-6,4),.south⟩,⟨(-6,0),.south⟩⟩,
  ⟨g6,⟨(-4,2),.south⟩,⟨(-4,-4),.south⟩⟩]

private def late : List Segment := [
  ⟨g7,⟨(-4,-4),.south⟩,⟨(-3,-4),.east⟩⟩,
  ⟨g8,⟨(-5,-6),.east⟩,⟨(-1,-6),.east⟩⟩,
  ⟨g9,⟨(-3,-4),.east⟩,⟨(4,-4),.north⟩⟩,
  ⟨g10,⟨(4,-4),.north⟩,⟨(3,-3),.north⟩⟩,
  ⟨g11,⟨(5,-5),.north⟩,⟨(5,-1),.north⟩⟩,
  ⟨g12,⟨(3,-3),.north⟩,⟨(5,5),.north⟩⟩,
  ⟨g13,⟨(5,5),.north⟩,⟨(1,4),.west⟩⟩,
  ⟨g14,⟨(3,6),.west⟩,⟨(-1,6),.west⟩⟩,
  ⟨g15,⟨(1,4),.west⟩,⟨(-5,5),.north⟩⟩,
  ⟨g16,⟨(-5,5),.north⟩,⟨(-5,3),.south⟩⟩,
  ⟨g17,⟨(-7,5),.south⟩,⟨(-7,1),.south⟩⟩,
  ⟨g18,⟨(-5,3),.south⟩,⟨(-5,-5),.south⟩⟩,
  ⟨g19,⟨(-5,-5),.south⟩,⟨(-4,-5),.east⟩⟩,
  ⟨g20,⟨(-6,-7),.east⟩,⟨(-2,-7),.east⟩⟩,
  ⟨g21,⟨(-4,-5),.east⟩,⟨(5,-5),.north⟩⟩,
  ⟨g22,⟨(5,-5),.north⟩,⟨(4,-4),.north⟩⟩,
  ⟨g23,⟨(6,-6),.north⟩,⟨(6,-2),.north⟩⟩,
  ⟨g24,⟨(4,-4),.north⟩,⟨(6,6),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(4,4),.north⟩,(2,2)⟩
  south := ⟨⟨(-4,-4),.south⟩,(-2,-2)⟩
  entry := 240
  linear := 212
  quadratic := 32
  southOffset := 32
  southGrowth := 16

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := ordered
  ledgers := ledgers

theorem sharp : (PrefixCertificate.sample opening 209).count (0,0)=16 ∧
    (PrefixCertificate.sample opening 208).peak<16 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,24,28,32,36,44,48,84,104,108,112,128,200,208] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<209 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRRLRLRRRLRRLLLR
