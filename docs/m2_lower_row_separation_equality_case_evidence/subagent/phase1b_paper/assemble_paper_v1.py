"""Assemble a paper file from paper_v1_template.md by cutting the Part B (i) clauses out of the parent audit.

Text processing only: run as `python3 -I assemble_paper_v1.py OUTPUT_PATH`; it starts no process. For each marker line
`@@CUT:<key>@@` of the template it takes, from the named line of the parent audit, the substring that begins at the
start marker (which must occur exactly once in that line) and ends with the first occurrence of the end marker after
it, and writes it as «<substring>»[M2:<parent path>:<line>]. It refuses to overwrite an existing output file and
prints, per cut, the line, the length and the first and last 40 characters.
"""

import hashlib
import os
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
PARENT_REL = 'docs/m2_top_right_first_contact_shared_base_curve_audit.md'
TEMPLATE = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/paper_v1_template.md'
CUTS = [
    ('B1', 29, 'Its private proof:', 'support arc;'),
    ('B2a', 71, 'Separation: derived on paper', 'can share (S5).'),
    ('B2b', 71, 'First unsupported implication, for the separation:', 'single departure.'),
    ('B2c', 73, 'Given δ(q★) = 1, (S) is equivalent to:', '(NP, claim A).'),
    ('B2d', 75, 'given δ(q★) = 1, equivalently', 'Parity.blank.'),
    ('B2e', 75, 'the version for every first-contact y fails', '(S5).'),
]


def main():
    if len(sys.argv) not in (2, 3):
        print('usage: assemble_paper_v1.py [TEMPLATE_PATH] OUTPUT_PATH', file=sys.stderr)
        return 2
    template = sys.argv[1] if len(sys.argv) == 3 else TEMPLATE
    out = sys.argv[-1]
    if os.path.exists(out):
        print('refusing to overwrite ' + out, file=sys.stderr)
        return 1
    parent_raw = open(REPO + '/' + PARENT_REL, 'rb').read()
    lines = parent_raw.decode('utf-8').split('\n')
    text = open(template, encoding='utf-8').read()
    print('template ' + template)
    for key, ln, start, end in CUTS:
        line = lines[ln - 1]
        if line.count(start) != 1:
            print('%s: start marker occurs %d times in line %d' % (key, line.count(start), ln), file=sys.stderr)
            return 1
        i = line.index(start)
        j = line.find(end, i)
        if j < 0:
            print('%s: end marker not found after the start in line %d' % (key, ln), file=sys.stderr)
            return 1
        cut = line[i:j + len(end)]
        if '«' in cut or '»' in cut:
            print('%s: the cut contains a quotation mark of the paper' % key, file=sys.stderr)
            return 1
        marker = '@@CUT:' + key + '@@'
        if text.count(marker) != 1:
            print('%s: marker count %d in the template' % (key, text.count(marker)), file=sys.stderr)
            return 1
        text = text.replace(marker, '«' + cut + '»[M2:' + PARENT_REL + ':' + str(ln) + ']')
        print('%s: parent line %d, %d characters: %s ... %s' % (key, ln, len(cut), cut[:40], cut[-40:]))
    if '@@CUT:' in text:
        print('an unreplaced marker remains', file=sys.stderr)
        return 1
    raw = text.encode('utf-8')
    with open(out, 'xb') as handle:
        handle.write(raw)
    print('parent sha256 ' + hashlib.sha256(parent_raw).hexdigest())
    print('written ' + out + ', sha256 ' + hashlib.sha256(raw).hexdigest() + ', ' + str(text.count('\n')) + ' lines')
    return 0


if __name__ == '__main__':
    sys.exit(main())
