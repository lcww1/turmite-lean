"""Text processing only (Phase 4, Task A, section 4): compare the two private helpers that ColumnHistory.lean proves
again with their models in the accepted SouthSide.lean, line range against line range, byte for byte.

  python3 -I p4_helper_compare.py OUT

Reads exactly two named files of the repository and writes OUT (exclusive creation); prints the result. Starts no
process.
"""
import hashlib
import sys

NEW = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean'
OLD = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean'
PAIRS = [('topRight_cell_unique', (96, 105), (89, 98)),
         ('topRight_cell_one_departure', (108, 125), (101, 118))]


def span(lines, first, last):
    return ''.join(lines[first - 1:last]).encode('utf-8')


def main(out_path):
    new_lines = open(NEW, encoding='utf-8').read().splitlines(keepends=True)
    old_lines = open(OLD, encoding='utf-8').read().splitlines(keepends=True)
    out = []
    for name, (a, b), (c, d) in PAIRS:
        x = span(new_lines, a, b)
        y = span(old_lines, c, d)
        out.append(f'{name}: ColumnHistory.lean lines {a}-{b} ({len(x)} bytes, sha256 {hashlib.sha256(x).hexdigest()}) '
                   f'vs SouthSide.lean lines {c}-{d} ({len(y)} bytes, sha256 {hashlib.sha256(y).hexdigest()}): '
                   f'{"IDENTICAL" if x == y else "DIFFERENT"}; first line of each: {new_lines[a - 1].strip()[:60]!r} / '
                   f'{old_lines[c - 1].strip()[:60]!r}')
        out.append(f'   preceding docstring lines differ by design: {new_lines[a - 2].strip()[:70]!r} / '
                   f'{old_lines[c - 2].strip()[:70]!r}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p4_helper_compare.py OUT')
    main(sys.argv[1])
