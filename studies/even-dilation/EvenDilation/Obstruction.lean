import EvenDilation.Examples

/-! # No fixed additive correction for RLLLLRRR modulo four -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

namespace Obstruction

/-- A one-letter phase shift beyond the two phases available at k = 2. -/
def quarterShift : Word :=
  ⟨[.right,.left,.left,.left,.left,.right,.right,.right], by decide⟩

theorem quarterRuns : RunsDivisible 4 quarterShift :=
  runsDivisible_of_changes _ 4 0 (by decide) (by decide)

theorem quarterTrace :
    pose (orbit quarterShift 4) = home ∧
    crossings (orbit quarterShift) home 4 = 1 ∧
    crossings (orbit quarterShift) (next (shown quarterShift (orbit quarterShift 4)) home) 4 = 0 := by
  decide

/-- No choice of labels multiplied by two can make these two residues equal. -/
theorem quarterImpossible (label : Position → Nat) :
    let p := next (shown quarterShift (orbit quarterShift 4)) home
    (crossings (orbit quarterShift) home 4 + 2 * label home) % 4 ≠
    (crossings (orbit quarterShift) p 4 + 2 * label p) % 4 := by
  dsimp only
  rw [quarterTrace.2.1, quarterTrace.2.2]
  omega


def eastEntry : Position := ((1,0), .east)

def contourStep (t : Nat) := next (shown quarterShift (orbit quarterShift t))
def afterAt (t j : Nat) := follow (shown quarterShift (orbit quarterShift t)) home j
def N (t : Nat) (p : Position) := crossings (orbit quarterShift) p t

/- The same two sides lie on one contour at two positive returns. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem samePair :
    pose (orbit quarterShift 4) = home ∧
    pose (orbit quarterShift 32) = home ∧
    afterAt 4 5 = eastEntry ∧ afterAt 32 1 = eastEntry ∧
    N 4 home = 1 ∧ N 4 eastEntry = 1 ∧ N 32 home = 4 ∧ N 32 eastEntry = 2 := by
  decide

/-- The actual invariant would impose this equality on successive sides at each return. -/
def LocalAt (f : Position → Nat) (t : Nat) :=
  ∀ p, Proper p → (N t (contourStep t p) + f (contourStep t p)) % 4 = (N t p + f p) % 4

theorem along {t : Nat} {f : Position → Nat} (h : LocalAt f t) (j : Nat) :
    (N t (afterAt t j) + f (afterAt t j)) % 4 = (N t home + f home) % 4 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (h (afterAt t j) (proper_follow _ j)).trans ih

/-- Even arbitrary time-independent per-side offsets modulo four fail for this word.
    Both times used here are strictly positive. -/
theorem noFixedOffset :
    ¬ ∃ f : Position → Nat, ∀ t, 0 < t → pose (orbit quarterShift t) = home → LocalAt f t := by
  obtain ⟨a,b,c,d,e,g,i,j⟩ := samePair
  rintro ⟨f,h⟩
  have h4 := along (h 4 (by decide) a) 5
  have h32 := along (h 32 (by decide) b) 1
  rw [c,e,g] at h4
  rw [d,i,j] at h32
  omega

end Obstruction

end TurmiteLean.EvenDilation
