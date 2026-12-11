"""Text processing only: check the seven FROZEN files of the milestone under one tree (Phase 3, steps 0, 4 and 9).

  python3 -I frozen_check.py ROOT OUT

ROOT: an absolute tree root (the repository or the disposable checkout). For each of the seven files named in section
1 of the Phase 3 brief it reads ROOT/<file> and compares lines (LF count), bytes and sha256 with the frozen values
copied below from that section. It writes the table to OUT (exclusive creation) and prints it; the exit status is 0
when all seven agree and 1 otherwise. It starts no process.
"""
import hashlib
import sys

FROZEN = [
    ('TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean', 231, 17817,
     'ab44878d8723b9aed7785dbc9b7fae5da19ced347bd71132e98da795773d74c2'),
    ('TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean', 256, 20137,
     '705758a9a36db6fd446dc14b26f4502a9de2bae8f1feee93b108a0b28e5db0b6'),
    ('scripts/plateau_north_edge_history/KernelAudit.lean', 82, 5502,
     '16ae36e2cce9b51afc5c5699d55c1f503876622c53102e95fba50220d0a33dd5'),
    ('scripts/plateau_north_edge_history/TheoremStatements.lean', 8, 1093,
     'f06254387e6238622885049895754f0b08fb17313a289e9a117be5bee322dc57'),
    ('scripts/plateau_north_edge_history/check_outputs.py', 527, 29338,
     'b5af60c6ac08e02968284789322f87c37c96cc1c52c53e4546cdaa5880482c12'),
    ('scripts/plateau_north_edge_history/expected_theorem_statements.txt', 85, 5713,
     '93d7f1f3411c30f83cf740f977646cf7f4a25c05f61570c373f7cb216bb2f20d'),
    ('scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh', 516, 35655,
     '25e72ab55cce7139736fcdc372d49a34b708ef4a72e5d0e262c1dfc6eff2d905'),
]


def main(root, out):
    lines = [f'frozen check of {root}']
    good = 0
    for rel, n_lines, n_bytes, digest in FROZEN:
        try:
            data = open(root.rstrip('/') + '/' + rel, 'rb').read()
        except OSError as error:
            lines.append(f'{rel}: UNREADABLE ({error})')
            continue
        got = (data.count(b'\n'), len(data), hashlib.sha256(data).hexdigest())
        same = got == (n_lines, n_bytes, digest)
        good += same
        lines.append(f'{rel}: lines {got[0]}, bytes {got[1]}, sha256 {got[2]}: {"EQUAL" if same else "DIFFERENT"}')
    lines.append(f'{good} of {len(FROZEN)} equal to the frozen values')
    with open(out, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    return 0 if good == len(FROZEN) else 1


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: frozen_check.py ROOT OUT')
    sys.exit(main(sys.argv[1], sys.argv[2]))
