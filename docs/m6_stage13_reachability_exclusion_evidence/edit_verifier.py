"""The four edits of scripts/verify_parity.sh for the m6-stage13-reachability-exclusion milestone (brief step 6), each an
ASSERTED single replacement on the baseline text (its sha256 is checked against the orchestrator's baseline hash list
B/tracked.sha256 and against the committed blob). Reads the baseline file, the hash list and the blob (printed), writes
the edited text to the given scratch path, and prints the unified diff. After the previous Lean milestone's
edit_verifier.py (a read-only model). The edits: (1) the header's milestone list gains m6-stage13-reachability-exclusion
as its last milestone (the line is re-wrapped into two header lines of at most 94 characters, as the header's lines
are); (2) the header's archive list gains docs/m6_stage13_zero_forcing_evidence after
docs/m6_stage13_residual_components_evidence (likewise two lines); (3) the python `historical` list gains
'docs/m6_stage13_zero_forcing_evidence' as its 72nd entry (on the list's last line, which then holds two entries like
the lines above it); (4) the compile loop gains `ReturnChronology Stage13ReturnWindow Stage13ReachabilityExclusion`
immediately before its last name `All`. Every existing name is kept.
Usage: python3 -I edit_verifier.py <baseline verify_parity.sh> <B/tracked.sha256> <out path>"""
import difflib, hashlib, re, subprocess, sys
src, hl, out = sys.argv[1], sys.argv[2], sys.argv[3]
raw = open(src, 'rb').read()
print('opened:', src)
listed = [l.split('  ', 1)[0] for l in open(hl, encoding='utf-8').read().split('\n') if l.endswith('  scripts/verify_parity.sh')]
print('opened:', hl, '; baseline hash of scripts/verify_parity.sh there:', listed)
assert len(listed) == 1 and hashlib.sha256(raw).hexdigest() == listed[0], 'baseline sha256 mismatch'
blob = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'cat-file', 'blob',
                       '4e2dbd47e4f64951b95b35c5eab717982c34f1d5:scripts/verify_parity.sh'], capture_output=True, check=True).stdout
print('blob read by: git -C /Users/liamwelsh/Claude/turmite-lean cat-file blob 4e2dbd47…:scripts/verify_parity.sh')
assert blob == raw, 'working file differs from the baseline blob'
t = raw.decode('utf-8')
def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)
e = t
e = once(e, '# m6-stage11-residual-components, m6-stage13-residual-components and m6-stage13-zero-forcing milestones).\n',
         '# m6-stage11-residual-components, m6-stage13-residual-components, m6-stage13-zero-forcing and\n'
         '# m6-stage13-reachability-exclusion milestones).\n')
e = once(e, '# docs/m6_stage11_residual_components_evidence, docs/m6_stage13_residual_components_evidence) or a path\n',
         '# docs/m6_stage11_residual_components_evidence, docs/m6_stage13_residual_components_evidence,\n'
         '# docs/m6_stage13_zero_forcing_evidence) or a path\n')
e = once(e, "              'docs/m6_stage13_residual_components_evidence']\n",
         "              'docs/m6_stage13_residual_components_evidence', 'docs/m6_stage13_zero_forcing_evidence']\n")
e = once(e, ' PairChangeConstraints Stage13ZeroForcing All; do\n',
         ' PairChangeConstraints Stage13ZeroForcing ReturnChronology Stage13ReturnWindow Stage13ReachabilityExclusion All; do\n')
hist_old = re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1)
hist_new = re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1)
lo = re.findall(r"'([^']+)'", hist_old); ln = re.findall(r"'([^']+)'", hist_new)
assert len(lo) == 71 and ln == lo + ['docs/m6_stage13_zero_forcing_evidence'], (len(lo), len(ln))
loop_old = re.search(r'^for module in (.*); do$', t, flags=re.M).group(1).split()
loop_new = re.search(r'^for module in (.*); do$', e, flags=re.M).group(1).split()
assert loop_new == loop_old[:-1] + ['ReturnChronology', 'Stage13ReturnWindow', 'Stage13ReachabilityExclusion', 'All'], loop_new[-5:]
hdr_old = re.findall(r'm6-[\w-]+', '\n'.join(t.split('\n')[:20]))
hdr_new = re.findall(r'm6-[\w-]+', '\n'.join(e.split('\n')[:21]))
assert hdr_new == hdr_old + ['m6-stage13-reachability-exclusion'], hdr_new[-3:]
arch_old = re.findall(r'docs/[\w]+', '\n'.join(t.split('\n')[20:53]))
arch_new = re.findall(r'docs/[\w]+', '\n'.join(e.split('\n')[21:55]))
assert arch_new == arch_old + ['docs/m6_stage13_zero_forcing_evidence'], arch_new[-3:]
width = max(len(l) for l in e.split('\n')[:60])
open(out, 'w', encoding='utf-8').write(e)
print('header milestones: %d -> %d (last: %s)' % (len(hdr_old), len(hdr_new), hdr_new[-1]))
print('header archive list entries: %d -> %d (last: %s)' % (len(arch_old), len(arch_new), arch_new[-1]))
print('historical entries: %d -> %d (the 72nd: %s)' % (len(lo), len(ln), ln[-1]))
print('compile-loop entries: %d -> %d (last five: %s)' % (len(loop_old), len(loop_new), ' '.join(loop_new[-5:])))
print('max width of the first 60 lines of the edited file: %d' % width)
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
