"""Text processing only: assemble /private/tmp/claude-501/s/287161708042/scratchpad/neh/conform.lean.

Reads the hand-written part /private/tmp/claude-501/s/287161708042/scratchpad/neh/conform_head.lean (sections (i) to
(vi)) and the orchestrator's fixed targets file
/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/targets_fixed.lean (read-only). Section (vii) is
generated: for each of the two propositions of the targets file (the text between a line-initial `#check (` and the next
` : Prop)`), the line `example : <proposition> :=` followed by `@<name>` of the matching public theorem; the
propositions are copied by script, not retyped. Then, for each theorem, `#check @<name>` plainly and under
`set_option pp.proofs true in`, and `#print axioms <name>`; then the namespace end.
"""
import hashlib
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
OPEN = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/targets_fixed.lean'
NS = 'TurmiteLean.Highways.PlateauNorthEdgeHistory'
NAMES = ('topRight_cell_even_and_south_history_eq_north_history',
         'topRight_cell_visit_iff_north_history_odd_of_gap_three')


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
# the comment line above each #check names its target: check the pairing instead of assuming it
for prop, name in zip(props, NAMES):
    k = targets.find(prop)
    preceding = targets[:k].rstrip('\n').split('\n')[-2]
    if name not in preceding:
        sys.exit('target name %s not on the comment line before its proposition: %r' % (name, preceding))
head = open(A + '/conform_head.lean', encoding='utf-8').read()
parts = [head.rstrip('\n') + '\n\n',
         '-- (vii) the two propositions of the fixed targets file, copied by script (mk_conform.py), not retyped\n']
for prop, name in zip(props, NAMES):
    parts.append('example : ' + prop + ' :=\n  @' + NS + '.' + name + '\n\n')
parts.append('-- the elaborated public signatures, plainly and with proofs printed\n')
for name in NAMES:
    parts.append('#check @' + NS + '.' + name + '\n')
    parts.append('set_option pp.proofs true in\n#check @' + NS + '.' + name + '\n')
for name in NAMES:
    parts.append('#print axioms ' + NS + '.' + name + '\n')
parts.append('\nend TurmiteLean.Highways.NorthEdgeHistoryConformance\n')
text = ''.join(parts)
with open(A + '/conform.lean', 'w', encoding='utf-8') as f:
    f.write(text)
print('wrote conform.lean: %d lines, %d bytes, sha256 %s' % (text.count('\n'), len(text.encode('utf-8')),
                                                             hashlib.sha256(text.encode('utf-8')).hexdigest()))
print('targets_fixed.lean sha256 %s' % hashlib.sha256(targets.encode('utf-8')).hexdigest())
