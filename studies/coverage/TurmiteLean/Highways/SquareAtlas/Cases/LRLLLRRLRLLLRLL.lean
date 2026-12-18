import TurmiteLean.Highways.SquareCircuit.Checks
import TurmiteLean.Highways.SquareAtlas.Circuit

/-! Parametric circuit, the sharp departure witness, and raw-turn probes. -/
namespace TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLRLL
open SquareCircuit SquareCircuit.SquareRule

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def early : List Segment := [
  ⟨g1,⟨(-3,5),.north⟩,⟨(1,3),.south⟩⟩,
  ⟨g2,⟨(-1,5),.south⟩,⟨(3,5),.south⟩⟩,
  ⟨g3,⟨(1,3),.south⟩,⟨(8,1),.east⟩⟩,
  ⟨g4,⟨(10,3),.east⟩,⟨(10,-1),.east⟩⟩,
  ⟨g5,⟨(8,1),.east⟩,⟨(5,-7),.south⟩⟩]

private def late : List Segment := [
  ⟨g6,⟨(5,-7),.south⟩,⟨(4,-5),.west⟩⟩,
  ⟨g7,⟨(6,-7),.west⟩,⟨(2,-7),.west⟩⟩,
  ⟨g8,⟨(4,-5),.west⟩,⟨(-6,1),.west⟩⟩,
  ⟨g9,⟨(-8,-1),.west⟩,⟨(-8,3),.west⟩⟩,
  ⟨g10,⟨(-6,1),.west⟩,⟨(-2,6),.north⟩⟩,
  ⟨g11,⟨(-2,6),.north⟩,⟨(0,4),.south⟩⟩,
  ⟨g12,⟨(-2,6),.south⟩,⟨(2,6),.south⟩⟩,
  ⟨g13,⟨(0,4),.south⟩,⟨(9,4),.east⟩⟩,
  ⟨g14,⟨(9,4),.east⟩,⟨(7,3),.south⟩⟩,
  ⟨g15,⟨(9,5),.south⟩,⟨(9,1),.south⟩⟩,
  ⟨g16,⟨(7,3),.south⟩,⟨(2,-8),.south⟩⟩,
  ⟨g17,⟨(4,-10),.south⟩,⟨(0,-10),.south⟩⟩,
  ⟨g18,⟨(2,-8),.south⟩,⟨(-7,-6),.west⟩⟩,
  ⟨g19,⟨(-7,-6),.west⟩,⟨(-5,-4),.east⟩⟩,
  ⟨g20,⟨(-7,-6),.east⟩,⟨(-7,-2),.east⟩⟩,
  ⟨g21,⟨(-5,-4),.east⟩,⟨(-5,7),.north⟩⟩]

def circuit : Circuit where
  opening := opening
  seed := g0
  early := early
  late := late
  north := ⟨⟨(-3,5),.north⟩,(-2,2)⟩
  south := ⟨⟨(5,-7),.south⟩,(2,-2)⟩
  entry := 454
  linear := 300
  quadratic := 64
  southOffset := 84
  southGrowth := 32

theorem certified : Certified circuit where
  toValid := by constructor <;> decide +kernel
  ordered := SquareRule.sorted
  ledgers := SquareRule.ledgers

theorem sharp : (PrefixCertificate.sample opening 209).count (0,0)=15 ∧
    (PrefixCertificate.sample opening 208).peak<15 := by decide +kernel

def probe (i : Fin opening.turns.length) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,84,88,164,204,208] : List Nat)[i.val]?.getD 0

theorem probes : ∀ i : Fin opening.turns.length, probe i<209 ∧
    (PrefixCertificate.sample opening (probe i)).read=i.val := by decide +kernel

end TurmiteLean.Highways.SquareAtlas.LRLLLRRLRLLLRLL
