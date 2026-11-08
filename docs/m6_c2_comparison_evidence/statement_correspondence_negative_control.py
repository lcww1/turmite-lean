"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from docs/m6_companion_tracing_evidence/statement_correspondence_negative_control.py.

Usage: python3 -I statement_correspondence_negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the four
  new modules, the new evidence's theorem_statements.txt and kernel_axiom_audit.txt, the prior evidence's
  theorem_statements.txt and kernel_axiom_audit.txt and docs/m6_c2_comparison_report.md (if present) are copied
  (rsync -a) into a FRESH scratch root; then ONE change is made in a copy:
  control = classical:     (mandatory) in the copy of the new kernel_axiom_audit.txt, the record line
                           "'TurmiteLean.Parity.c2Core' depends on axioms: [propext]" becomes
                           "'TurmiteLean.Parity.c2Core' depends on axioms: [propext, Classical.choice, Quot.sound]"
                           (a classical decision inside the finite core);
  control = guard:         (mandatory) in the copy of the new theorem_statements.txt, the printed statement of
                           c2PiOk_readsOf_iff has its "∀ (hx : R.erase.PiDom x)," replaced by "∃ (hx : R.erase.PiDom x),"
                           (the guard turned into a membership requirement);
  control = onedirection:  (recommended) in the printed statement of c2_accepted_iff, "fuel).IsAccepted ↔" becomes
                           "fuel).IsAccepted →" (one direction of compatibility only);
  control = timestamp:     (recommended) in the printed statement of c2F1Ok_readsOf_iff, "tableExchanged F₁ r₂" becomes
                           "tableExchanged F r₂" (the lap table dropped);
  control = oracle:        (recommended) the printed signature of c2Compare is made to take an additional oracle argument
                           "({ c // ¬R.Material c } → TurmiteLean.Rotor)" (a freely supplied oracle);
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root> (with CORRESPONDENCE_DRYRUN=1 only when the data root is
  not the repository). The log is written to <out_file>. Expected: checker exit 1, the data root unchanged."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/c2_comparison')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('classical', 'guard', 'onedirection', 'timestamp', 'oracle'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('C2Reads', 'C2Core', 'C2Compare', 'C2Correctness')]
rel_stmts = 'docs/m6_c2_comparison_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_c2_comparison_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_companion_tracing_evidence/theorem_statements.txt',
                   'docs/m6_companion_tracing_evidence/kernel_axiom_audit.txt']
if (DATA / 'docs/m6_c2_comparison_report.md').exists():
    rels.append('docs/m6_c2_comparison_report.md')
for r in rels:
    (NR / r).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['rsync', '-a', str(DATA / r), str(NR / r)], check=True, cwd=str(S))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
data_before = {r: sha(DATA / r) for r in rels}
target = rel_audit if control == 'classical' else rel_stmts
copy = NR / target
orig = copy.read_text(encoding='utf-8')
assert orig == (DATA / target).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
lines = orig.split('\n')
P = 'TurmiteLean.Parity.'
def head_index(name):
    k = [i for i, l in enumerate(lines) if l.startswith(P + name + ' :')]
    assert len(k) == 1, (name, k)
    return k[0]
def block_end(a):
    b = a + 1
    while b < len(lines) and lines[b].startswith(' '):
        b += 1
    return b
def replace_once(a, b, old, new):
    k = [i for i in range(a, b) if old in lines[i]]
    assert len(k) == 1 and lines[k[0]].count(old) == 1, (old, k)
    before = lines[k[0]]
    lines[k[0]] = lines[k[0]].replace(old, new)
    return before, lines[k[0]]
if control == 'classical':
    old = "'TurmiteLean.Parity.c2Core' depends on axioms: [propext]"
    k = [i for i, l in enumerate(lines) if l == old]
    assert len(k) == 1, k
    lines[k[0]] = "'TurmiteLean.Parity.c2Core' depends on axioms: [propext, Classical.choice, Quot.sound]"
    what = f'record line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'a classical decision (Classical.choice, Quot.sound) inside the finite comparison core c2Core'
elif control == 'guard':
    a = head_index('c2PiOk_readsOf_iff'); b = block_end(a)
    o, n = replace_once(a, b, '∀ (hx : R.erase.PiDom x),', '∃ (hx : R.erase.PiDom x),')
    what = f'in the printed statement of c2PiOk_readsOf_iff, line changed: {o!r} -> {n!r}'
    meaning = 'the guarded clause replaced by a stronger membership requirement (∃ hx instead of ∀ hx)'
elif control == 'onedirection':
    a = head_index('c2_accepted_iff'); b = block_end(a)
    o, n = replace_once(a, b, 'fuel).IsAccepted ↔', 'fuel).IsAccepted →')
    what = f'in the printed statement of c2_accepted_iff, line changed: {o!r} -> {n!r}'
    meaning = 'acceptance stated in one direction only (soundness without completeness)'
elif control == 'timestamp':
    a = head_index('c2F1Ok_readsOf_iff'); b = block_end(a)
    o, n = replace_once(a, b, 'tableExchanged F₁ r₂', 'tableExchanged F r₂')
    what = f'in the printed statement of c2F1Ok_readsOf_iff, line changed: {o!r} -> {n!r}'
    meaning = 'the F1 comparison against the ORIGINAL table instead of the computed lap table (the lap table dropped)'
else:
    a = head_index('c2Compare'); b = block_end(a)
    assert b - a == 2 and lines[a] == 'TurmiteLean.Parity.c2Compare : TurmiteLean.Parity.StoredArcState →' \
        and lines[a + 1] == '  TurmiteLean.Parity.Observation → TurmiteLean.Parity.SymbolTable → Nat → TurmiteLean.Parity.C2Outcome', lines[a:b]
    new = ['TurmiteLean.Parity.c2Compare : (R : TurmiteLean.Parity.StoredArcState) →',
           '  ({ c // ¬R.Material c } → TurmiteLean.Rotor) →',
           '    TurmiteLean.Parity.Observation → TurmiteLean.Parity.SymbolTable → Nat → TurmiteLean.Parity.C2Outcome']
    what = f'printed signature of c2Compare changed: {lines[a:b]!r} -> {new!r}'
    lines[a:b] = new
    meaning = 'an additional freely supplied oracle ({ c // ¬R.Material c } → Rotor) among the inputs of c2Compare'
copy.write_text('\n'.join(lines), encoding='utf-8')
env = dict(os.environ); env['CORRESPONDENCE_ROOT'] = str(NR)
if not real: env['CORRESPONDENCE_DRYRUN'] = '1'
r = subprocess.run(['python3', '-I', str(checker)], env=env, capture_output=True, text=True, cwd=str(S))
out = r.stdout + r.stderr
data_after = {rr: sha(DATA / rr) for rr in rels}
fails = [l for l in out.splitlines() if l.startswith('FAIL')]
head = [f'Negative control ({control}) of statement_correspondence_check.py (the failure exit): the same, unchanged checker is run',
        'against a scratch copy of its data in which ONE illicit change was made. Nothing in the repository was mutated.',
        'time (GMT): ' + datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S'),
        f'data root: {DATA}', f'scratch root: {NR}',
        f'mutated file: {target} (scratch copy only); {what}', f'  meaning: {meaning}',
        f'checker: {checker} (sha256 {sha(checker)})',
        f'checker exit status: {r.returncode} (expected 1); FAIL lines: {len(fails)}']
for f in fails: head.append('  ' + f[:600])
head.append('data files of the data root, sha256 unchanged by the control: ' + str(data_before == data_after))
for rr in rels: head.append(f'  {data_before[rr]}  {rr}' + ('' if data_before[rr] == data_after[rr] else '   CHANGED'))
head.append('----- checker output -----')
out_file.write_text('\n'.join(head) + '\n' + out, encoding='utf-8')
print('\n'.join(head[:9 + len(fails)]))
sys.exit(0 if (r.returncode == 1 and data_before == data_after and fails) else 2)
