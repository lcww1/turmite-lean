"""Generate the three modules of the m6-stage13-reachability-exclusion milestone (adapted from the previous Lean
milestone's gen_modules.py, a read-only model in docs/m6_stage13_zero_forcing_evidence). Each module is a template
<templates dir>/<Module>.lean.tmpl whose @@S<n>@@ placeholders are replaced by the statement texts EXTRACTED BY SCRIPT
from the fixed statements file (never retyped); a statement block is the proposition after the colon and is inserted
as it is. Every placeholder must sit in `theorem <its fixed name> : @@S<n>@@ :=`.
Usage: python3 -I gen_modules.py <statements_s13rx.md> <templates dir> <out dir> <combined.lean> [--with-failing-example]
Writes <out dir>/ReturnChronology.lean, Stage13ReturnWindow.lean, Stage13ReachabilityExclusion.lean,
<out dir>/gen_blocks.txt and the combined draft (import TurmiteLean.Parity.All, then the three module bodies without
their import lines). Prints every file it opened and wrote."""
import hashlib, os, re, sys
STATEMENTS_SHA = '69640ad33dabc786e23b51884f09b6e5293eb3d84726dd2c40ac59bb925c8eb1'
stmts, tdir, odir, comb = sys.argv[1:5]
failing = '--with-failing-example' in sys.argv[5:]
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
blocks = re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', text, flags=re.S)
labels = [b[0] for b in blocks]
expected = ['S%d' % k for k in range(1, 24)]
assert labels == expected, labels
B = {}
for lab, name, body in blocks:
    assert '\n' not in body, lab
    B[lab] = (name, body)
lit = re.findall(r"## The commission's literal text of section 4 \(for the conformance file only\)\n\n```lean\n(.*?)\n```",
                 text, flags=re.S)
assert len(lit) == 1 and '\n' not in lit[0]
gb = ['# Extracted by gen_modules.py from the fixed statements file statements_s13rx.md (sha256 %s);' % STATEMENTS_SHA,
      '# label, name, text (the proposition after the colon)', '']
for lab, name, body in blocks:
    gb += ['[%s] %s' % (lab, name), body, '']
gb += ['[LIT4] the commission\'s literal text of section 4 (conformance only)', lit[0], '']
wr(os.path.join(odir, 'gen_blocks.txt'), '\n'.join(gb))
MODULES = [('ReturnChronology', ['S1', 'S2', 'S3']),
           ('Stage13ReturnWindow', ['S%d' % k for k in range(4, 16)]),
           ('Stage13ReachabilityExclusion', ['S%d' % k for k in range(16, 24)])]
outs = []
for mod, labs in MODULES:
    t = rd(os.path.join(tdir, mod + '.lean.tmpl'))
    found = re.findall(r'@@(S\d+)@@', t)
    assert found == labs, (mod, found)
    for lab in found:
        name, body = B[lab]
        needle = 'theorem %s : @@%s@@ :=' % (name, lab)
        assert t.count(needle) == 1, ('theorem name does not match its block', mod, lab, name)
        t = t.replace('@@%s@@' % lab, body)
    assert '@@' not in t
    wr(os.path.join(odir, mod + '.lean'), t)
    outs.append((mod, t))
parts = ['import TurmiteLean.Parity.All', '']
for nm, body in outs:
    parts.append('/-! ## scratch combined draft: %s -/' % nm)
    parts.append('\n'.join(l for l in body.split('\n') if not l.startswith('import ')).strip('\n'))
    parts.append('')
if failing:
    parts.append('example : ¬ (0 : Nat) = 0 := by decide')
    parts.append('')
wr(comb, '\n'.join(parts))
print('statement blocks extracted:', len(blocks), '; inserted:', sum(len(l) for _, l in MODULES))
for nm, body in outs:
    print('module %s: %d lines' % (nm, len(body.split('\n')) - 1))
print('failing example appended:', failing)
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('files written (%d):' % len(WROTE))
for p in WROTE:
    print('  ' + p)
