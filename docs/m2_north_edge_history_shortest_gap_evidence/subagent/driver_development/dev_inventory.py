"""Text processing only: the inventory of a development destination of the new focused driver (Phase 2, step 3).

  python3 -I dev_inventory.py DEV OUT

Reads the identity stream, the declarations table and the transcript of DEV (never changed) and writes OUT (exclusive
creation): one line per declaration with its index, kind, defining module (decoded from the table), the name as the
transcript prints it (the quoted part of the record's text) and its dependencies (decoded from the stream); then the
totals (N, public, private, generated auxiliaries) and the count per defining module, by the shapes of W9; then the
size and sha256 of each file of DEV. It starts no process.
"""
import hashlib
import os
import sys

TAG = 'plateau_north_edge_history'
NS = ['TurmiteLean', 'Highways', 'PlateauNorthEdgeHistory']
TARGETS = ['topRight_cell_even_and_south_history_eq_north_history',
           'topRight_cell_visit_iff_north_history_odd_of_gap_three']


def decode(field):
    out = []
    for part in field.split('/')[1:]:
        out.append(bytes.fromhex(part[2:]).decode('utf-8') if part.startswith('s:') else part[2:])
    return out


def main(dev, out_path):
    stream = open(dev + '/' + TAG + '_kernel_identities.txt', encoding='ascii').read().split('\n')[:-1]
    table = open(dev + '/' + TAG + '_kernel_declarations.txt', encoding='ascii').read().split('\n')[:-1]
    transcript = open(dev + '/' + TAG + '_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
    lines = []
    counts = {'public': 0, 'private': 0, 'auxiliary': 0, 'other': 0}
    per_module = {}
    primary = set()
    records = []
    for i, (s, t) in enumerate(zip(stream[1:-1], table[1:-1])):
        sf, tf = s.split(' '), t.split(' ')
        name = decode(sf[2])
        deps = ['.'.join(decode(f)) for f in sf[4:4 + int(sf[3])]]
        module = '.'.join(decode(tf[3]))
        text = bytes.fromhex(sf[-1]).decode('utf-8')
        if text != transcript[i]:
            sys.exit(f'transcript line {i} differs from the record text')
        printed = text[1:text.index("'", 1)]
        records.append((i, tf[2], module, printed, deps, name))
    for i, kind, module, printed, deps, name in records:
        if name[:3] == NS and len(name) == 4 and name[3] in TARGETS:
            cls = 'public'
            primary.add(tuple(name))
        elif name[0] == '_private' and len(name) == 4 + 1 + 1 + 3 + 1:
            cls = 'private'
            primary.add(tuple(name))
        else:
            cls = None
        records[i] = (i, kind, module, printed, deps, name, cls)
    for n, (i, kind, module, printed, deps, name, cls) in enumerate(records):
        if cls is None:
            cls = 'auxiliary' if tuple(name[:-1]) in primary and name[-1].startswith('_proof_') else 'other'
        counts[cls] += 1
        short = module.split('.')[-1]
        per_module[short] = per_module.get(short, 0) + 1
        lines.append(f'{i} | {kind} | {module} | {printed} | deps [{", ".join(deps)}] | {cls}')
    lines.append(f'N = {len(records)}; public {counts["public"]}; private P = {counts["private"]}; '
                 f'generated auxiliaries A = {counts["auxiliary"]}; other {counts["other"]}')
    lines.append('per defining module: ' + ', '.join(f'{m} {per_module[m]}' for m in sorted(per_module)))
    lines.append('stream header: ' + stream[0] + ' | trailer: ' + stream[-1])
    lines.append('table header: ' + table[0] + ' | last line: ' + table[-1])
    for f in sorted(os.listdir(dev)):
        data = open(dev + '/' + f, 'rb').read()
        lines.append(f'file {f}: {len(data)} bytes, {data.count(b"\n")} lines, sha256 {hashlib.sha256(data).hexdigest()}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: dev_inventory.py DEV OUT')
    main(sys.argv[1], sys.argv[2])
