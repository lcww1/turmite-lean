"""Generate the two modules of the m6-stage13-zero-forcing milestone (adapted by this milestone's agent from the previous
milestone agent's gen_modules.py, a read-only model). Module 1 (PairChangeConstraints.lean) is hand-written in
<src dir> and copied unchanged; module 2 (Stage13ZeroForcing.lean) is the template <templates dir>/Stage13ZeroForcing
.lean.tmpl with its @@D<n>@@ / @@S<n>@@ placeholders replaced by the definition and statement texts EXTRACTED BY SCRIPT
from the fixed statements file (never retyped). A statement block is inserted without its outer parentheses and
" : Prop"; a definition block is inserted as it is.
Usage: python3 -I gen_modules.py <statements_s13zf.md> <src dir> <templates dir> <out dir> <combined.lean>
       [--with-failing-example]
Writes <out dir>/PairChangeConstraints.lean, <out dir>/Stage13ZeroForcing.lean, <out dir>/gen_blocks.txt and the
combined draft (import TurmiteLean.Parity.All, then the two module bodies without their import lines). Prints every file
it opened and wrote."""
import hashlib, os, re, sys
STATEMENTS_SHA = '4f105a964f6761cd46a30b8b397024005c2b49e6f5bbfcd191742d118315ce7e'
stmts, sdir, tdir, odir, comb = sys.argv[1:6]
failing = '--with-failing-example' in sys.argv[6:]
OPENED, WROTE = [], []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
def wr(p, t):
    WROTE.append(p)
    open(p, 'w', encoding='utf-8').write(t)
raw = open(stmts, 'rb').read()
OPENED.append(stmts)
assert hashlib.sha256(raw).hexdigest() == STATEMENTS_SHA, 'statements sha256 mismatch'
text = raw.decode('utf-8')
blocks = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', text, flags=re.S)
labels = [b[0] for b in blocks]
expected = (['D1'] + ['S%d' % k for k in range(1, 24)] + ['D2', 'D3', 'D4', 'D5'] + ['S%d' % k for k in range(24, 31)]
            + ['D6'] + ['S%d' % k for k in range(31, 38)])
assert labels == expected, labels
B = {}
for lab, name, body in blocks:
    assert '\n' not in body, lab
    if lab.startswith('S'):
        assert body.startswith('(') and body.endswith(' : Prop)'), lab
        B[lab] = (name, body[1:-len(' : Prop)')])
    else:
        assert body.startswith('def ' + name + ' ') or body.startswith('noncomputable def ' + name + ' '), lab
        B[lab] = (name, body)
gb = ['# Extracted by gen_modules.py from the fixed statements file statements_s13zf.md (sha256 %s);' % STATEMENTS_SHA,
      '# label, name, text (statement blocks without the outer parentheses and " : Prop")', '']
for lab, name, body in blocks:
    gb += ['[%s] %s' % (lab, name), B[lab][1], '']
wr(os.path.join(odir, 'gen_blocks.txt'), '\n'.join(gb))
m1 = rd(os.path.join(sdir, 'PairChangeConstraints.lean'))
t = rd(os.path.join(tdir, 'Stage13ZeroForcing.lean.tmpl'))
found = re.findall(r'@@((?:D|S)\d+)@@', t)
assert found == expected, found
for lab in found:
    name, body = B[lab]
    if lab.startswith('S'):
        needle = 'theorem %s : @@%s@@ :=' % (name, lab)
        assert t.count(needle) == 1, ('theorem name does not match its block', lab, name)
    else:
        assert t.count('\n@@%s@@\n' % lab) == 1, lab
    t = t.replace('@@%s@@' % lab, body)
assert '@@' not in t
wr(os.path.join(odir, 'PairChangeConstraints.lean'), m1)
wr(os.path.join(odir, 'Stage13ZeroForcing.lean'), t)
parts = ['import TurmiteLean.Parity.All', '']
for nm, body in (('PairChangeConstraints', m1), ('Stage13ZeroForcing', t)):
    parts.append('/-! ## scratch combined draft: %s -/' % nm)
    parts.append('\n'.join(l for l in body.split('\n') if not l.startswith('import ')).strip('\n'))
    parts.append('')
if failing:
    parts.append('example : ¬ (0 : Nat) = 0 := by decide')
    parts.append('')
wr(comb, '\n'.join(parts))
print('blocks extracted and inserted:', len(found), '(definitions %d, statements %d)' %
      (sum(1 for l in found if l[0] == 'D'), sum(1 for l in found if l[0] == 'S')))
print('module 1 lines:', len(m1.split('\n')) - 1, '; module 2 lines:', len(t.split('\n')) - 1,
      '; failing example appended:', failing)
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('files written (%d):' % len(WROTE))
for p in WROTE:
    print('  ' + p)
