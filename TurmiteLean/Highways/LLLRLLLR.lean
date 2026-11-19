import TurmiteLean.Highways.PrefixCertificate

/-!
# The blank highway shared by every extension of LLLRLLLR

The literal blank trajectory translates by (−2,−2) in 52 steps.
The shared certificate checker computes the sites read during one block and their
forward translates from the rule. The onset checks distinguish position alone
from the full position, heading and old-symbol trace.
-/

namespace TurmiteLean.Highways.LLLRLLLR

def opening : List Rotor := [.left, .left, .left, .right, .left, .left, .left, .right]

def pattern : PrefixCertificate.Pattern where
  opening := ⟨opening, by decide⟩
  start := 79
  period := 52
  drift := (-2,-2)

def rule (suffix : List Rotor) : Word := pattern.word suffix

def trace (suffix : List Rotor) (t : Nat) : Reading := (orbit (rule suffix) t).observe

def southwest (k : Nat) (c : Cell) : Cell := PrefixCertificate.shift pattern.drift k c

def translate (k : Nat) (v : Reading) : Reading := PrefixCertificate.translate pattern.drift k v

-- All four finite obligations reduce inside Lean's kernel.
set_option maxRecDepth 8192

theorem checked : PrefixCertificate.Checked pattern := by decide +kernel

private theorem primitiveX : PrefixCertificate.PrimitiveX pattern := by decide +kernel
private theorem fullOnset : PrefixCertificate.StartsAt pattern id 79 := by decide +kernel
private theorem pathOnset : PrefixCertificate.StartsAt pattern Reading.cell 78 := by decide +kernel

/-- A 52-step return with the correct drift, heading and old symbol can still fail
the count-field reset. Step 51 is such a return on this same blank orbit. -/
example :
    (PrefixCertificate.sample pattern.opening 103).observe =
      translate 1 (PrefixCertificate.sample pattern.opening 51).observe ∧
    ¬ PrefixCertificate.Checked { pattern with start := 51 } := by decide +kernel

/-- Every suffix shares the empty suffix's block, including heading and old symbol. -/
theorem blank_highway (suffix : List Rotor) (k j : Nat) (hj : j < 52) :
    trace suffix (79+52*k+j) = translate k (trace [] (79+j)) :=
  PrefixCertificate.blank_highway checked suffix k j hj

theorem same_trace_from_blank (a b : List Rotor) (t : Nat) : trace a t = trace b t :=
  PrefixCertificate.same_trace_from_blank checked a b t

theorem only_first_eight_read (suffix : List Rotor) (t : Nat) : (trace suffix t).symbol < 8 :=
  PrefixCertificate.only_opening_read checked suffix t

theorem exact_trace_onset (suffix : List Rotor) (s : Nat) :
    (∀ t, s ≤ t → trace suffix (t+52) = translate 1 (trace suffix t)) ↔ 79 ≤ s :=
  PrefixCertificate.exact_onset checked id fullOnset suffix s

theorem exact_path_onset (suffix : List Rotor) (s : Nat) :
    (∀ t, s ≤ t → (trace suffix (t+52)).cell = southwest 1 (trace suffix t).cell) ↔ 78 ≤ s :=
  PrefixCertificate.exact_onset checked Reading.cell pathOnset suffix s

theorem period_multiple_of_fifty_two (suffix : List Rotor) (s p : Nat) (dx : Int)
    (periodic : ∀ t, s ≤ t → (trace suffix (t+p)).cell.1 = (trace suffix t).cell.1 + dx) :
    52 ∣ p :=
  PrefixCertificate.period_dvd checked primitiveX suffix s p dx periodic

end TurmiteLean.Highways.LLLRLLLR
