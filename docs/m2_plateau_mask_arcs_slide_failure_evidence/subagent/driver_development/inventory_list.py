# inventory_list.py -- print the inventory of a driver destination: index, kind, module, name as the transcript prints
# it, and the dependency status; plus totals per module and per kind. Reads only; writes the listing to OUT.
# Usage: python3 -I inventory_list.py EVIDENCE_DIR OUT
import sys

ev, out_path = sys.argv[1], sys.argv[2]


def decode_ident(field):
    parts = field.split('/')[1:]
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts)


table = open(ev + '/plateau_slide_failure_kernel_declarations.txt', 'rb').read()[:-1].decode('ascii').split('\n')
transcript = open(ev + '/plateau_slide_failure_kernel_axiom_audit.txt', 'rb').read().decode('utf-8').split('\n')
assert transcript[-1] == ''
transcript = transcript[:-1]
rows = [line.split(' ') for line in table[1:-1]]
assert len(rows) == len(transcript)
per_module = {}
per_kind = {}
lines = []
for (tag, i, kind, module, name), text in zip(rows, transcript):
    shown = text[1:text.index("' ")]
    status = text[text.index("' ") + 2:]
    m = decode_ident(module).split('.')[-1]
    per_module[m] = per_module.get(m, 0) + 1
    per_kind[kind] = per_kind.get(kind, 0) + 1
    assert decode_ident(name) == shown, (decode_ident(name), shown)
    lines.append('%s %s %s %s | %s' % (i, kind, decode_ident(module), shown, status))
summary = ['records: %d' % len(rows),
           'per module: ' + ', '.join('%s %d' % (k, per_module[k]) for k in sorted(per_module)),
           'per kind: ' + ', '.join('%s %d' % (k, per_kind[k]) for k in sorted(per_kind))]
with open(out_path, 'w', encoding='utf-8') as handle:
    handle.write('\n'.join(summary + lines) + '\n')
print('\n'.join(summary + lines))
