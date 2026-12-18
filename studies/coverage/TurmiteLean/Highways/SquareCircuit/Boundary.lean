import TurmiteLean.Highways.SquareCircuit.Checkpoints
import TurmiteLean.Highways.SquareCircuit.Geometry

/-! Two checkpoints in each double lap, with the history bound valid between them. -/
namespace TurmiteLean.Highways.SquareCircuit.SquareRule
open PrefixCertificate

/-- First checkpoint after the seed, then the length of each complete double lap. -/
def northTime : Nat → Nat
  | 0 => 454
  | n+1 => northTime n+364+128*n

def southTime (n : Nat) := northTime n+84+32*n

theorem northTime_closed (n : Nat) : northTime n=454+300*n+64*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [northTime,ih,Nat.mul_succ,Nat.add_mul]
    omega

theorem southTime_closed (n : Nat) : southTime n=538+332*n+64*n*n := by
  simp only [southTime,northTime_closed]; omega

theorem elapsed (n : Nat) : (itinerary plan (n+1)).length=northTime n := by
  induction n with
  | zero => simpa only [itinerary,List.range_succ,List.range_zero,List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,northTime] using seed_length
  | succ n ih =>
    rw [itinerary_succ,List.length_append,ih,layer_split,List.length_append,early_length,late_length]
    simp only [northTime]; omega

theorem northern (ordered : Ordered plan) (books : ∀ z, Good (book (lanes plan) (grid z))) (n : Nat) :
    (⟨(sample opening (northTime n)).cell,(sample opening (northTime n)).heading⟩ : Pose)=corner1 n ∧
    (sample opening (northTime n)).peak≤15 := by
  simpa only [elapsed] using replay_checkpoint ordered books (n:=n+1) (ys:=[]) (by simp) (full_chain n)

theorem southern (ordered : Ordered plan) (books : ∀ z, Good (book (lanes plan) (grid z))) (n : Nat) :
    (⟨(sample opening (southTime n)).cell,(sample opening (southTime n)).heading⟩ : Pose)=corner6 n := by
  have h := replay_checkpoint ordered books (ys:=layer late (n+1)) (n:=n+2)
    (by rw [itinerary_succ,layer_split,List.append_assoc]) ((full_chain n).append (early_chain n))
  simpa only [List.length_append,elapsed,early_length,southTime,Nat.add_assoc] using h.1

theorem northTime_ge (n : Nat) : n≤northTime n := by
  induction n with
  | zero => omega
  | succ n ih => simp only [northTime]; omega

theorem global_peak (ordered : Ordered plan) (books : ∀ z, Good (book (lanes plan) (grid z))) (t : Nat) :
    (sample opening t).peak≤15 :=
  Nat.le_trans (sample_peak_mono opening (northTime_ge t)) (northern ordered books t).2

end TurmiteLean.Highways.SquareCircuit.SquareRule
