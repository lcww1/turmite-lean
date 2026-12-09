"""Scratch generator (subagent, Phase 1, step 5): text processing only, run as
`python3 -I gen_conform.py TARGETS HEAD OUT`.

It reads the orchestrator's targets file TARGETS (read-only input), extracts the eight `#check (P : Prop)` blocks with
the `-- <label> <name>` line before each, and writes OUT = the text of HEAD (the hand-written conformance examples)
followed by (viii) one `example : P := @<full name>` per block, the proposition copied character for character from
TARGETS (only the `#check (` before it and the ` : Prop)` after it are removed), and then, for each of the eight
names, `#check @name`, the same under `set_option pp.proofs true in`, and `#print axioms name`. It starts no process.
"""

import re
import sys

NAMESPACE = 'TurmiteLean.Highways.PlateauFirstContactVisitCount'
EXPECTED = [
    ('TC1', 'firstContact_later_visits_pos'),
    ('TC2', 'firstContact_later_visits_mod_four'),
    ('TC3', 'firstContact_four_le_later_visits_of_not_exchanged'),
    ('TG3', 'firstContact_exchanged_of_gap_three'),
    ('TG4', 'firstContact_later_counts_of_gap_four_of_not_exchanged'),
    ('TE1', 'topRight_cell_shares_iff_onGamma_succ'),
    ('TE2', 'topRight_cell_not_shares_iff_onGamma_succ_succ'),
    ('TE3', 'topRight_cell_onGamma_succ_xor_succ_succ'),
]
LABEL_LINE = re.compile(r'^-- (T[CGE][0-9]) ([A-Za-z_][A-Za-z0-9_]*)$')


def extract(lines):
    blocks = []
    i = 0
    while i < len(lines):
        match = LABEL_LINE.match(lines[i])
        if match:
            label, name = match.group(1), match.group(2)
            j = i + 1
            if not lines[j].startswith('#check ('):
                raise SystemExit('no #check after the label line ' + str(i + 1))
            body = []
            while True:
                body.append(lines[j])
                if lines[j].endswith(' : Prop)'):
                    break
                j += 1
            body[0] = body[0][len('#check ('):]
            body[-1] = body[-1][:-len(' : Prop)')]
            blocks.append((label, name, body, i + 1, j + 1))
            i = j + 1
        else:
            i += 1
    return blocks


def main(arguments):
    if len(arguments) != 3:
        raise SystemExit('usage: gen_conform.py TARGETS HEAD OUT')
    targets, head, out = arguments
    with open(targets, encoding='utf-8') as handle:
        lines = handle.read().split('\n')
    blocks = extract(lines)
    found = [(label, name) for label, name, _, _, _ in blocks]
    if found != EXPECTED:
        raise SystemExit('unexpected blocks: ' + repr(found))
    with open(head, encoding='utf-8') as handle:
        text = handle.read()
    parts = [text.rstrip('\n'), '', '-- (viii) the eight propositions of targets_fixed.lean, copied by gen_conform.py',
             'namespace FcvConformTargets',
             'open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation '
             'TurmiteLean.Highways.PlateauFirstContact', '']
    for label, name, body, first, last in blocks:
        parts.append('-- ' + label + ' ' + name + ' (targets_fixed.lean lines ' + str(first) + ' to ' + str(last) + ')')
        parts.append('example : ' + body[0])
        parts.extend(body[1:])
        parts[-1] = parts[-1] + ' :='
        parts.append('  @' + NAMESPACE + '.' + name)
        parts.append('')
    parts.append('end FcvConformTargets')
    parts.append('')
    parts.append('-- the elaborated signatures, plain and with pp.proofs, and the dependencies')
    for label, name, _, _, _ in blocks:
        full = NAMESPACE + '.' + name
        parts.append('#check @' + full)
        parts.append('set_option pp.proofs true in')
        parts.append('#check @' + full)
        parts.append('#print axioms ' + full)
    with open(out, 'w', encoding='utf-8') as handle:
        handle.write('\n'.join(parts) + '\n')
    for label, name, body, first, last in blocks:
        print(label, name, 'lines', first, 'to', last, 'body lines', len(body))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
