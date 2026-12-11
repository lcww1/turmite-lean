"""Text processing only: build a scratch copy of the F2 draft with the fixed F2 proposition appended as an example.

Reads /private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/targets_fixed.lean (read-only) and
/private/tmp/claude-501/s/287161708042/scratchpad/neh/draft_GapThreeCriterion.lean; writes
/private/tmp/claude-501/s/287161708042/scratchpad/neh/draft_GapThreeCriterion_check.lean. The proposition is copied
from the targets file by script (the text between a line-initial `#check (` and the next ` : Prop)`, second
occurrence), not retyped.
"""
import sys

OPEN = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/targets_fixed.lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'


def propositions(text):
    out = []
    pos = 0
    while True:
        i = text.find('\n#check (', pos)
        if i < 0:
            break
        i += 1
        j = text.find(' : Prop)', i)
        if j < 0:
            sys.exit('unterminated #check')
        out.append(text[i + len('#check ('):j])
        pos = j + 1
    return out


targets = open(OPEN, encoding='utf-8').read()
props = propositions(targets)
if len(props) != 2:
    sys.exit('expected two propositions, found %d' % len(props))
draft = open(A + '/draft_GapThreeCriterion.lean', encoding='utf-8').read()
end_line = 'end TurmiteLean.Highways.PlateauNorthEdgeHistory\n'
if not draft.endswith(end_line):
    sys.exit('draft does not end with the namespace end line')
body = draft[:-len(end_line)]
check = (body + 'example : ' + props[0] + ' :=\n  @topRight_cell_even_and_south_history_eq_north_history\n\n'
         + 'example : ' + props[1] + ' :=\n  @topRight_cell_visit_iff_north_history_odd_of_gap_three\n\n' + end_line)
with open(A + '/draft_GapThreeCriterion_check.lean', 'w', encoding='utf-8') as f:
    f.write(check)
print('wrote draft_GapThreeCriterion_check.lean; proposition lines:', [p.count('\n') + 1 for p in props])
