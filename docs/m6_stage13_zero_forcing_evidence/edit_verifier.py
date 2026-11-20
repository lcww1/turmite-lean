"""The four edits of scripts/verify_parity.sh for the m6-stage13-zero-forcing milestone (brief step 6), each an ASSERTED
single replacement on the baseline text (sha256 d8eb6f28…). Reads the baseline file (printed), writes the edited text to
the given scratch path, and prints the unified diff. The edits: (1) the header's milestone list gains
m6-stage13-zero-forcing as its last milestone; (2) the header's archive list gains
docs/m6_stage13_residual_components_evidence after docs/m6_stage11_residual_components_evidence; (3) the python
`historical` list gains 'docs/m6_stage13_residual_components_evidence' as its 71st entry; (4) the compile loop gains
`PairChangeConstraints Stage13ZeroForcing` immediately before its last name `All`. Every existing name is kept.
Usage: python3 -I edit_verifier.py <baseline verify_parity.sh> <out path>"""
import difflib, hashlib, re, sys
src, out = sys.argv[1], sys.argv[2]
raw = open(src, 'rb').read()
print('opened:', src)
assert hashlib.sha256(raw).hexdigest() == 'd8eb6f2881b652b38abda7edc3186bd9f73709f4dbeb87bfd14d2ad0a8574b42'
t = raw.decode('utf-8')
def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)
e = t
e = once(e, '# m6-stage11-residual-components and m6-stage13-residual-components milestones).\n',
         '# m6-stage11-residual-components, m6-stage13-residual-components and m6-stage13-zero-forcing milestones).\n')
e = once(e, '# docs/m6_stage11_residual_components_evidence) or a path\n',
         '# docs/m6_stage11_residual_components_evidence, docs/m6_stage13_residual_components_evidence) or a path\n')
e = once(e, "'docs/m6_stage9_residual_components_evidence', 'docs/m6_stage11_residual_components_evidence']\n",
         "'docs/m6_stage9_residual_components_evidence', 'docs/m6_stage11_residual_components_evidence',\n"
         "              'docs/m6_stage13_residual_components_evidence']\n")
e = once(e, ' Stage13ResidualTarget Stage13Lookahead All; do\n',
         ' Stage13ResidualTarget Stage13Lookahead PairChangeConstraints Stage13ZeroForcing All; do\n')
hist_old = re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1)
hist_new = re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1)
lo = re.findall(r"'([^']+)'", hist_old); ln = re.findall(r"'([^']+)'", hist_new)
assert len(lo) == 70 and ln == lo + ['docs/m6_stage13_residual_components_evidence'], (len(lo), len(ln))
loop_old = re.search(r'^for module in (.*); do$', t, flags=re.M).group(1).split()
loop_new = re.search(r'^for module in (.*); do$', e, flags=re.M).group(1).split()
assert loop_new == loop_old[:-1] + ['PairChangeConstraints', 'Stage13ZeroForcing', 'All'], loop_new[-4:]
open(out, 'w', encoding='utf-8').write(e)
print('historical entries: %d -> %d (the 71st: %s)' % (len(lo), len(ln), ln[-1]))
print('compile-loop entries: %d -> %d (last four: %s)' % (len(loop_old), len(loop_new), ' '.join(loop_new[-4:])))
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
