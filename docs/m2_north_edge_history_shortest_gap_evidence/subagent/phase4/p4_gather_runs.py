"""Text processing only (Phase 4, Task A): summarise my own record files of Phases 1, 1b and 3.

  python3 -I p4_gather_runs.py OUT

Reads only files under A (named one by one below), writes OUT (exclusive creation) and prints it. Starts no process.
"""
import hashlib
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
RUN_KEYS = ['parity', 'f2f3', 'trc', 'lrs', 'sss', 'fcv', 'ags', 'neh', 'build']
BUILD_FILES = ['build_ColumnHistory.txt', 'build_ColumnHistory_2.txt', 'build_ColumnHistory_3.txt',
               'build_GapThreeCriterion.txt', 'build_GapThreeCriterion_2.txt', 'build_repository.txt',
               'lean_ColumnHistory.txt', 'lean_ColumnHistory_2.txt', 'lean_ColumnHistory_3.txt',
               'lean_GapThreeCriterion.txt', 'lean_GapThreeCriterion_2.txt',
               'inventory_out.txt', 'inventory_out_2.txt', 'conform_out.txt', 'conform_out_2.txt',
               'conform_out_3.txt', 'scan.txt', 'scan_2.txt']


def lines_of(data):
    text = data.decode('utf-8')
    parts = text.split('\n')
    if parts and parts[-1] == '':
        parts = parts[:-1]
    return parts


def describe(name, data):
    parts = lines_of(data)
    out = [f'{name}: lines {data.count(b"\n")}, bytes {len(data)}, sha256 {hashlib.sha256(data).hexdigest()}']
    out.append(f'   last line: {parts[-1] if parts else "(empty)"!r}')
    counts = {word: sum(1 for line in parts if word in line)
              for word in ['Replayed', 'Built', 'Compiled', 'Build completed']}
    bad = sum(1 for line in parts if re.search('warning|error', line, re.I))
    out.append(f'   counts: {counts}; lines matching warning|error (case-insensitive): {bad}')
    return out, parts


def main(out_path):
    out = []
    for key in RUN_KEYS:
        for kind in ['start', 'exit']:
            data = open(f'{A}/record_{key}_{kind}.txt', 'rb').read()
            out.append(f'record_{key}_{kind}.txt ({len(data)} bytes): {data.decode("utf-8").strip()!r}')
        data = open(f'{A}/record_{key}_run.txt', 'rb').read()
        described, parts = describe(f'record_{key}_run.txt', data)
        out.extend(described)
        for number, line in enumerate(parts, 1):
            if 'Build completed' in line or 'PlateauNorthEdgeHistory' in line or (
                    key != 'parity' and 'Compiled' in line):
                out.append(f'   line {number}: {line[:160]}')
    for name in BUILD_FILES:
        data = open(f'{A}/{name}', 'rb').read()
        described, parts = describe(name, data)
        out.extend(described)
        for number, line in enumerate(parts, 1):
            if 'Build completed' in line or 'exit' in line.lower()[:12]:
                out.append(f'   line {number}: {line[:160]}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p4_gather_runs.py OUT')
    main(sys.argv[1])
