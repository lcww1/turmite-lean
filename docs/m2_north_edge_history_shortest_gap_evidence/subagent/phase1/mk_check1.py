"""Text processing only: build a scratch copy of the F1 draft with the fixed F1 proposition appended as an example.

Reads /private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/targets_fixed.lean (the orchestrator's fixed
targets, read-only) and /private/tmp/claude-501/s/287161708042/scratchpad/neh/draft_ColumnHistory.lean; writes
/private/tmp/claude-501/s/287161708042/scratchpad/neh/draft_ColumnHistory_check.lean. The proposition is copied from
the targets file by script (the text between `#check (` and the closing ` : Prop)` of the first #check), not retyped.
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
draft = open(A + '/draft_ColumnHistory.lean', encoding='utf-8').read()
end_line = 'end TurmiteLean.Highways.PlateauNorthEdgeHistory\n'
if not draft.endswith(end_line):
    sys.exit('draft does not end with the namespace end line')
body = draft[:-len(end_line)]
check = (body + 'example : ' + props[0] + ' :=\n  @topRight_cell_even_and_south_history_eq_north_history\n\n' + end_line)
with open(A + '/draft_ColumnHistory_check.lean', 'w', encoding='utf-8') as f:
    f.write(check)
print('wrote draft_ColumnHistory_check.lean; F1 proposition lines:', props[0].count('\n') + 1)
