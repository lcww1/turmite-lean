import TurmiteLean.Highways.FaceParity.Thirteen
import TurmiteLean.Highways.FaceParity.Eight
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways Credit
namespace Witnesses
def pair (l r : Word) (bound : Nat) : Prop :=
  (∀ T, T ≤ bound * visits l T ∧ T ≤ bound * rightVisits r T) ∧
  (∀ b, ∃ t, b ≤ t ∧ room (orbit l t) = (0,0)) ∧
  (∀ b, ∃ t, b ≤ t ∧ rightFace (orbit r t).cell (orbit r t).heading = (0,0)) ∧
  (¬ TranslatedTail (fun t => (orbit l t).cell)) ∧
  (¬ TranslatedTail (fun t => (orbit r t).cell))

theorem use_bound {w v : Word} {r b : Nat} (h : Verdict w v r) (hb : r ≤ b) :
    pair w v b := by
  refine ⟨fun T => ?_,h.2.2⟩
  have u := h.2.1 T
  exact ⟨Nat.le_trans u.1 (Nat.mul_le_mul_right _ hb), Nat.le_trans u.2 (Nat.mul_le_mul_right _ hb)⟩

/-- Displays exact nonempty literal strings. Each theorem checks the actual letter
    sequence against its named word, independently of the generator's label. -/
def spelling (w : Word) : String := String.ofList (w.turns.map fun a => if a = .left then 'L' else 'R')
def check (l r : String) (b : Nat) : Prop :=
  ∃ w v, spelling w = l ∧ spelling v = r ∧ pair w v b

theorem allThirteen :
    check "LLLLLLLLLRLR" "RRRRRRRRRLRL" 15 ∧
    check "LLLLLLLLLLRLR" "RRRRRRRRRRLRL" 15 ∧
    check "LLLLLLLLLRLRL" "RRRRRRRRRLRLR" 15 ∧
    check "LLLLLLLLLLLRLR" "RRRRRRRRRRRLRL" 15 ∧
    check "LLLLLLLLLLRLRL" "RRRRRRRRRRLRLR" 15 ∧
    check "LLLLLLLLLRLRLL" "RRRRRRRRRLRLRR" 15 ∧
    check "LLLLLLLLLLLLRLR" "RRRRRRRRRRRRLRL" 15 ∧
    check "LLLLLLLLLLLRLRL" "RRRRRRRRRRRLRLR" 15 ∧
    check "LLLLLLLLLLLRRRR" "RRRRRRRRRRRLLLL" 15 ∧
    check "LLLLLLLLLLRLRLL" "RRRRRRRRRRLRLRR" 15 ∧
    check "LLLLLLLLLLRRLRR" "RRRRRRRRRRLLRLL" 15 ∧
    check "LLLLLLLLLRLRLLL" "RRRRRRRRRLRLRRR" 15 ∧
    check "LLLLLLLLLRRLLRR" "RRRRRRRRRLLRRLL" 15 := by
  exact ⟨⟨Words.LLLLLLLLLRLR,Words.RRRRRRRRRLRL,rfl,rfl,use_bound Words.check_LLLLLLLLLRLR (by decide)⟩,
    ⟨Words.LLLLLLLLLLRLR,Words.RRRRRRRRRRLRL,rfl,rfl,use_bound Words.check_LLLLLLLLLLRLR (by decide)⟩,
    ⟨Words.LLLLLLLLLRLRL,Words.RRRRRRRRRLRLR,rfl,rfl,use_bound Words.check_LLLLLLLLLRLRL (by decide)⟩,
    ⟨Words.LLLLLLLLLLLRLR,Words.RRRRRRRRRRRLRL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLRLR (by decide)⟩,
    ⟨Words.LLLLLLLLLLRLRL,Words.RRRRRRRRRRLRLR,rfl,rfl,use_bound Words.check_LLLLLLLLLLRLRL (by decide)⟩,
    ⟨Words.LLLLLLLLLRLRLL,Words.RRRRRRRRRLRLRR,rfl,rfl,use_bound Words.check_LLLLLLLLLRLRLL (by decide)⟩,
    ⟨Words.LLLLLLLLLLLLRLR,Words.RRRRRRRRRRRRLRL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLLRLR (by decide)⟩,
    ⟨Words.LLLLLLLLLLLRLRL,Words.RRRRRRRRRRRLRLR,rfl,rfl,use_bound Words.check_LLLLLLLLLLLRLRL (by decide)⟩,
    ⟨Words.LLLLLLLLLLLRRRR,Words.RRRRRRRRRRRLLLL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLRRRR (by decide)⟩,
    ⟨Words.LLLLLLLLLLRLRLL,Words.RRRRRRRRRRLRLRR,rfl,rfl,use_bound Words.check_LLLLLLLLLLRLRLL (by decide)⟩,
    ⟨Words.LLLLLLLLLLRRLRR,Words.RRRRRRRRRRLLRLL,rfl,rfl,use_bound Words.check_LLLLLLLLLLRRLRR (by decide)⟩,
    ⟨Words.LLLLLLLLLRLRLLL,Words.RRRRRRRRRLRLRRR,rfl,rfl,use_bound Words.check_LLLLLLLLLRLRLLL (by decide)⟩,
    ⟨Words.LLLLLLLLLRRLLRR,Words.RRRRRRRRRLLRRLL,rfl,rfl,use_bound Words.check_LLLLLLLLLRRLLRR (by decide)⟩⟩

theorem allEight :
    check "LLLLLLLLLLLLLRLR" "RRRRRRRRRRRRRLRL" 16 ∧
    check "LLLLLLLLLLLLRLLR" "RRRRRRRRRRRRLRRL" 16 ∧
    check "LLLLLLLLLLLLRLRL" "RRRRRRRRRRRRLRLR" 16 ∧
    check "LLLLLLLLLLLRLRLL" "RRRRRRRRRRRLRLRR" 16 ∧
    check "LLLLLLLLLLLRRLRR" "RRRRRRRRRRRLLRLL" 16 ∧
    check "LLLLLLLLLLRLRLLL" "RRRRRRRRRRLRLRRR" 16 ∧
    check "LLLLLLLLLLRRLRRL" "RRRRRRRRRRLLRLLR" 16 ∧
    check "LLLLLLLLLRLRLLLL" "RRRRRRRRRLRLRRRR" 16 := by
  exact ⟨⟨Words.LLLLLLLLLLLLLRLR,Words.RRRRRRRRRRRRRLRL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLLLRLR (by decide)⟩,
    ⟨Words.LLLLLLLLLLLLRLLR,Words.RRRRRRRRRRRRLRRL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLLRLLR (by decide)⟩,
    ⟨Words.LLLLLLLLLLLLRLRL,Words.RRRRRRRRRRRRLRLR,rfl,rfl,use_bound Words.check_LLLLLLLLLLLLRLRL (by decide)⟩,
    ⟨Words.LLLLLLLLLLLRLRLL,Words.RRRRRRRRRRRLRLRR,rfl,rfl,use_bound Words.check_LLLLLLLLLLLRLRLL (by decide)⟩,
    ⟨Words.LLLLLLLLLLLRRLRR,Words.RRRRRRRRRRRLLRLL,rfl,rfl,use_bound Words.check_LLLLLLLLLLLRRLRR (by decide)⟩,
    ⟨Words.LLLLLLLLLLRLRLLL,Words.RRRRRRRRRRLRLRRR,rfl,rfl,use_bound Words.check_LLLLLLLLLLRLRLLL (by decide)⟩,
    ⟨Words.LLLLLLLLLLRRLRRL,Words.RRRRRRRRRRLLRLLR,rfl,rfl,use_bound Words.check_LLLLLLLLLLRRLRRL (by decide)⟩,
    ⟨Words.LLLLLLLLLRLRLLLL,Words.RRRRRRRRRLRLRRRR,rfl,rfl,use_bound Words.check_LLLLLLLLLRLRLLLL (by decide)⟩⟩
end Witnesses
end TurmiteLean.Highways.FaceParity
