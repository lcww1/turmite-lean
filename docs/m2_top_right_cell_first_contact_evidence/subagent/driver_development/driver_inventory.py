"""Phase 2, step 3 (text only): the inventory of a development destination of the new driver, decoded from its identity
stream, its declarations table and its transcript, with a cross-check against the Phase 1 inventory file.

Usage: python3 -I driver_inventory.py DESTINATION
"""
import re
import sys

dest = sys.argv[1].rstrip('/')
PREFIX = dest + '/plateau_top_right_cell_'
PHASE1 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/inventory_out_run2.txt'


def ident(field):
    parts = field.split('/')
    k = int(parts[0])
    assert len(parts) == k + 1, field
    out = []
    for p in parts[1:]:
        if p.startswith('s:'):
            out.append(bytes.fromhex(p[2:]).decode('utf-8'))
        else:
            assert p.startswith('n:'), p
            out.append(p[2:])
    return out


stream = open(PREFIX + 'kernel_identities.txt', encoding='ascii').read().split('\n')[:-1]
table = open(PREFIX + 'kernel_declarations.txt', encoding='ascii').read().split('\n')[:-1]
transcript = open(PREFIX + 'kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
print('stream header :', stream[0])
print('stream trailer:', stream[-1])
print('table header  :', table[0])
print('table end     :', table[-1])
records = stream[1:-1]
rows = table[1:-1]
assert len(records) == len(rows) == len(transcript), (len(records), len(rows), len(transcript))
NS = ['TurmiteLean', 'Highways', 'PlateauTopRightCell']
TARGET = NS + ['topRight_cell_ne_first_contact']
counts = {'public': 0, 'private': 0, 'auxiliary': 0, 'other': 0}
modules = {}
names_here = set()
print()
print('index | kind | defining module | class | name as the transcript prints it | dependencies')
for i, (rec, row, line) in enumerate(zip(records, rows, transcript)):
    f = rec.split(' ')
    assert f[0] == 'D' and int(f[1]) == i
    name = ident(f[2])
    d = int(f[3])
    deps = ['.'.join(ident(x)) for x in f[4:4 + d]]
    text = bytes.fromhex(f[-1]).decode('utf-8')
    assert text == line, (i, text, line)
    g = row.split(' ')
    assert g[0] == 'I' and int(g[1]) == i and ident(g[4]) == name
    kind, module = g[2], ident(g[3])
    modules['.'.join(module)] = modules.get('.'.join(module), 0) + 1
    private_shape = ['_private'] + module + ['0'] + NS
    if name == TARGET:
        cls = 'public'
    elif len(name) == len(private_shape) + 1 and name[:len(private_shape)] == private_shape:
        cls = 'private'
    elif re.fullmatch(r'_proof_[0-9]+_[0-9]+', name[-1]):
        cls = 'auxiliary'
    else:
        cls = 'other'
    counts[cls] += 1
    shown = re.match(r"'([^']*)'", line).group(1)
    names_here.add(shown)
    print('%d | %s | %s | %s | %s | %s' % (i, kind, '.'.join(module), cls, shown, '[' + ', '.join(deps) + ']'))
print()
print('N = %d; public %d; private (P) %d; generated auxiliaries (A) %d; other %d' % (
    len(records), counts['public'], counts['private'], counts['auxiliary'], counts['other']))
print('per defining module:', ', '.join('%s %d' % kv for kv in sorted(modules.items())))
phase1 = set()
for ln in open(PHASE1, encoding='utf-8'):
    m = re.match(r'(\S+) \| kind ', ln)
    if m:
        phase1.add(m.group(1))
print('Phase 1 inventory names: %d; driver names: %d; identical sets: %s' % (len(phase1), len(names_here),
                                                                             phase1 == names_here))
