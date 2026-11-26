"""Step 7 (a control beyond the reviewed audit's three fixtures). The reviewed ill-typed fixture replaces a theorem
body by its statement expression; this step does the same to ONE REAL record of this audit's export at a time: the theorem
named on the command line (one of the four principal theorems) gets its own statement expression as body. Exactly
one line of the export changes. nanoda, with the same policy, must reject the mutated export. Nothing is evaluated by Lean."""
import json, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

TARGET = sys.argv[1]
assert TARGET in PRINCIPAL, TARGET
SHORT = TARGET.rsplit('.', 1)[1]
src = W / 'exports/focused.ndjson'
dst = W / 'controls' / ('mutated-' + SHORT + '.ndjson')
assert not dst.exists()
names = ['']
changed = []
with src.open() as f, dst.open('w') as o:
    for line_number, line in enumerate(f, 1):
        d = json.loads(line)
        if 'in' in d:
            v = d.get('str', d.get('num'))
            prefix = names[v['pre']]
            names.append((prefix + '.' if prefix else '') + str(v.get('str', v.get('i'))))
        elif 'thm' in d and names[d['thm']['name']] == TARGET:
            old = d['thm']['value']
            d['thm']['value'] = d['thm']['type']
            assert old != d['thm']['type']
            new_line = json.dumps(d, separators=(',', ':')) + '\n'
            changed.append((line_number, old, d['thm']['type'], len(line), len(new_line)))
            o.write(new_line)
            continue
        o.write(line)
assert len(changed) == 1, changed
print('mutated record: line %d of the export; body index %d replaced by the statement index %d' % changed[0][:3])
a = src.read_bytes().split(b'\n'); b = dst.read_bytes().split(b'\n')
diff = [i + 1 for i, (x, y) in enumerate(zip(a, b)) if x != y]
print('lines: original %d, mutated %d | differing lines: %s' % (len(a) - 1, len(b) - 1, diff))
x, y = json.loads(a[diff[0] - 1]), json.loads(b[diff[0] - 1])
x['thm'].pop('value'); y['thm'].pop('value')
print('the differing line differs in the body index only:', x == y, '| mutated export sha256', sha256(dst))
assert len(diff) == 1 and x == y
cfg = json.loads((W / 'configs/focused.json').read_text())
cfg.update(export_file_path=str(dst), pp_declars=[], pp_output_path=str(W / 'controls' / ('mutated-' + SHORT + '-pretty.txt')))
(W / 'configs' / ('mutated-' + SHORT + '.json')).write_text(json.dumps(cfg, indent=2) + '\n')
(W / 'controls' / ('mutated-' + SHORT + '-pretty.txt')).write_text('')
rc = run('control-mutated-' + SHORT, [NANODA, W / 'configs' / ('mutated-' + SHORT + '.json')], W, dict(os.environ, RUST_BACKTRACE='1'), limit=600)
so = (W / 'logs' / ('control-mutated-' + SHORT + '.stdout')).read_text().strip()
se = (W / 'logs' / ('control-mutated-' + SHORT + '.stderr')).read_text().strip()
print('control mutated: exit %d | stdout %r | stderr first lines %r' % (rc, so[:120], ' / '.join(se.split('\n')[:3])[:260]))
res = json.loads((W / 'controls/results.json').read_text())
res['mutated-' + SHORT] = dict(exit=rc, expected='non-zero', stdout=so[:200], stderr_first_lines=se.split('\n')[:4], line=changed[0][0])
(W / 'controls/results.json').write_text(json.dumps(res, indent=2) + '\n')
assert rc != 0 and 'Checked' not in so, 'the mutated export was NOT rejected'
# the unmutated export is unchanged
print('original export sha256 unchanged:', sha256(src))
