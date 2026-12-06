"""Assemble the report's first version from main_text_v1_template.md (text processing only; python3 -I; no process).

Usage: python3 -I assemble_main_text_v1.py OUTPUT. It fills the placeholders of the template:
  @@SIXFILES@@   the table of the six new files (lines, bytes, sha256), computed from the files of the repository;
  @@STATEMENTS@@ the run of record's captured signatures, verbatim (asserted equal, byte for byte, to the driver's
                 expected_theorem_statements.txt, which the marker line names);
  @@CONTRACT@@   the commission's displayed contract, verbatim: lines 13 to 18 of the extracted commission, which
                 are lines 22 to 27 of the verbatim record (record line = commission line + 9);
  @@INVENTORY@@  the table of the run of record's five constants: index, kind and defining module from the
                 declarations table (identities decoded), the name as the transcript prints it, the dependencies;
  @@CUT:<key>@@  the affected clauses of the parent audit, cut from their lines, as block-quoted «…»[M2:…] lines.
It refuses to overwrite its output and prints what it filled.
"""

import hashlib
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
TEMPLATE = A + '/final/main_text_v4_template.md'  # the fourth version; main_text_v3.md came from
# main_text_v3_template.md, main_text_v2.md from main_text_v2_template.md, main_text_v1_r1.md from
# main_text_v1_template_b.md, dry run 1 of the first version from main_text_v1_template.md
COMMISSION = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_open/commission_lrs.txt'
RUN = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record/focused_lower_row_separation'
P = 'plateau_lower_row_separation'
PARENT_REL = 'docs/m2_top_right_first_contact_shared_base_curve_audit.md'
SIX = ['TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean',
       'scripts/plateau_lower_row_separation/KernelAudit.lean',
       'scripts/plateau_lower_row_separation/TheoremStatements.lean',
       'scripts/plateau_lower_row_separation/check_outputs.py',
       'scripts/plateau_lower_row_separation/expected_theorem_statements.txt',
       'scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh']
CUTS = [
    ('B1', 29, 'Its private proof:', 'support arc;'),
    ('B2a', 71, 'Separation: derived on paper', 'can share (S5).'),
    ('B2b', 71, 'First unsupported implication, for the separation:', 'single departure.'),
    ('B2c', 73, 'Given δ(q★) = 1, (S) is equivalent to:', '(NP, claim A).'),
    ('B2d', 75, 'given δ(q★) = 1, equivalently', 'Parity.blank.'),
    ('B2e', 75, 'the version for every first-contact y fails', '(S5).'),
]


def decode(field):
    out = []
    for part in field.split('/')[1:]:
        out.append(bytes.fromhex(part[2:]).decode('utf-8') if part.startswith('s:') else part[2:])
    return '.'.join(out)


def main():
    if len(sys.argv) != 2:
        print('usage: assemble_main_text_v1.py OUTPUT', file=sys.stderr)
        return 2
    out = sys.argv[1]
    if os.path.exists(out):
        print('refusing to overwrite ' + out, file=sys.stderr)
        return 1
    text = open(TEMPLATE, encoding='utf-8').read()

    rows = ['| path | lines | bytes | sha256 |', '|---|---|---|---|']
    for rel in SIX:
        data = open(REPO + '/' + rel, 'rb').read()
        rows.append('| `%s` | %d | %d | `%s` |' % (rel, data.count(b'\n'), len(data), hashlib.sha256(data).hexdigest()))
    six = '\n'.join(rows)

    captured = open(RUN + '/' + P + '_theorem_statements.txt', 'rb').read()
    expected = open(REPO + '/scripts/plateau_lower_row_separation/expected_theorem_statements.txt', 'rb').read()
    assert captured == expected
    n = captured.count(b'\n')
    statements = ('Verbatim from [M2:scripts/plateau_lower_row_separation/expected_theorem_statements.txt:1-%d]:\n\n'
                  '```text\n' % n) + captured.decode('utf-8') + '```'

    commission = open(COMMISSION, encoding='utf-8').read().split('\n')
    block = commission[12:18]
    assert block[0].lstrip().startswith('∃ c★ : Cell') and block[-1].rstrip().endswith('⟨y, b⟩).')
    contract = 'Verbatim from [C:22-27]:\n\n```text\n' + '\n'.join(block) + '\n```'

    table = open(RUN + '/' + P + '_kernel_declarations.txt', encoding='ascii').read().split('\n')[1:-2]
    transcript = open(RUN + '/' + P + '_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
    assert len(table) == len(transcript) == 5
    inv = ['| index | kind | defining module | name (as the transcript prints it) | dependencies |',
           '|---|---|---|---|---|']
    for row, line in zip(table, transcript):
        f = row.split(' ')
        m = re.fullmatch(r"'(.*)' depends on axioms: \[(.*)\]", line)
        assert m and m.group(1) == decode(f[4])
        inv.append('| %s | %s | `%s` | `%s` | %s |' % (f[1], {'thm': 'theorem'}.get(f[2], f[2]), decode(f[3]),
                                                        m.group(1), m.group(2)))
    inventory = '\n'.join(inv)

    for key, value in (('@@SIXFILES@@', six), ('@@STATEMENTS@@', statements), ('@@CONTRACT@@', contract),
                       ('@@INVENTORY@@', inventory)):
        assert text.count(key) == 1, key
        text = text.replace(key, value)

    lines = open(REPO + '/' + PARENT_REL, encoding='utf-8').read().split('\n')
    for key, ln, start, end in CUTS:
        line = lines[ln - 1]
        assert line.count(start) == 1, key
        i = line.index(start)
        j = line.find(end, i)
        assert j >= 0, key
        cut = line[i:j + len(end)]
        assert '«' not in cut and '»' not in cut
        marker = '@@CUT:' + key + '@@'
        assert text.count(marker) == 1, marker
        text = text.replace(marker, '> «' + cut + '»[M2:' + PARENT_REL + ':' + str(ln) + ']')
    assert '@@' not in text
    raw = text.encode('utf-8')
    with open(out, 'xb') as handle:
        handle.write(raw)
    print(six)
    print(inventory)
    print('written %s: %d lines, %d bytes, sha256 %s' % (out, text.count('\n'), len(raw), hashlib.sha256(raw).hexdigest()))
    return 0


if __name__ == '__main__':
    sys.exit(main())
