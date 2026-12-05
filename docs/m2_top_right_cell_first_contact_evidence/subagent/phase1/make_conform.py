"""Generate /private/tmp/claude-501/s/287161708042/scratchpad/trf/conform.lean (Phase 1, step 3). Text processing
only: it reads the orchestrator's targets file, copies its #check'ed proposition VERBATIM (no retyping) into
example (iv), and writes the conformance file with the separately written contract examples (i)-(iii).
"""
import hashlib

TARGETS = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_open/targets_fixed.lean'
OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/conform.lean'

src = open(TARGETS, encoding='utf-8').read()
# The targets file's docstring also mentions "`#check (P : Prop)`"; the command itself starts a line.
head = '\n#check ('
tail = ' : Prop)'
assert src.count(head) == 1, 'expected exactly one line starting with #check ( in the targets file'
start = src.index(head) + len(head)
j = src.index(tail, start)
assert src.rindex(tail) == j, 'expected no " : Prop)" after the one closing the #check'
assert src[j + len(tail):].strip() == 'end TurmiteLean.Highways.PlateauTopRightCell', 'unexpected text after the #check'
prop = src[start:j]

PART_A = '''import TurmiteLean.Highways.PlateauTopRightCell.FirstContact

/-!
Conformance check (Phase 1, step 3), written separately from the module. The contract is written from the
commission's notation: `TopRight F c` is the displayed predicate, `t r` the return time, `F` the half-open walk
footprint `walkFootprint Parity.blank (t u) (t v)`. Each example is closed by the published theorem applied to its
hypotheses and by nothing else. Example (iv) is the proposition of the orchestrator's targets file, copied into this
file by script, not retyped.
-/

namespace TopRightCellConformance
open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation TurmiteLean.Highways.PlateauFirstContact
open TurmiteLean.Highways.PlateauTopRightCell

/-- The commission's `TopRight F c`, the displayed predicate. -/
abbrev TopRight (F : List Cell) (c : Cell) : Prop :=
  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)

/-- The commission's `t(r)`. -/
noncomputable abbrev t (r : Nat) : Nat := returnTime Parity.blank blank_blockAligned.finiteRotorSupport r

-- (i) The contract for ordered odd return indices u < v with BlankReturnDataEq u v and FirstSinglePass u v ρ.
example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) :
    ∃ c : Cell, TopRight (walkFootprint Parity.blank (t u) (t v)) c ∧
      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧
      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) :=
  topRight_cell_ne_first_contact u v ρ hu hv huv h hρ

-- (ii) The commissioned case: in addition 4 ≤ ρ and the failure of the immediate +2 slide.
example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (_h4 : 4 ≤ ρ) (_hslide : ¬ BlankReturnDataEq (u + 2) (v + 2)) :
    ∃ c : Cell, TopRight (walkFootprint Parity.blank (t u) (t v)) c ∧
      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧
      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) :=
  topRight_cell_ne_first_contact u v ρ hu hv huv h hρ

-- (iii) The commissioned case at ρ = 4.
example (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v 4) (_h4 : 4 ≤ 4) (_hslide : ¬ BlankReturnDataEq (u + 2) (v + 2)) :
    ∃ c : Cell, TopRight (walkFootprint Parity.blank (t u) (t v)) c ∧
      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧
      (∀ y : Cell, SinglePass u v 4 y → c ≠ y) :=
  topRight_cell_ne_first_contact u v 4 hu hv huv h hρ

-- (iv) The proposition of the targets file, copied by script (begin of the copied text on the next line).
example : '''

PART_B = ''' := @topRight_cell_ne_first_contact
-- (end of example (iv))

#check @topRight_cell_ne_first_contact

set_option pp.proofs true in
#check @topRight_cell_ne_first_contact

#print axioms topRight_cell_ne_first_contact

end TopRightCellConformance
'''

text = PART_A + prop + PART_B
with open(OUT, 'x', encoding='utf-8') as fh:
    fh.write(text)
print('copied proposition: %d characters, %d lines, sha256 %s' % (
    len(prop), prop.count('\n') + 1, hashlib.sha256(prop.encode('utf-8')).hexdigest()))
print('wrote', OUT, len(text.encode('utf-8')), 'bytes,', text.count('\n'), 'LF')
print('copied proposition found again verbatim in the output:', prop in text)
