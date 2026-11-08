"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from the m6-c2-criterion agent's negative_control.py.

Usage: python3 -I negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the five
  new modules, the new evidence's theorem_statements.txt and kernel_axiom_audit.txt, the prior evidence's
  theorem_statements.txt and kernel_axiom_audit.txt and docs/m6_blank_replay_report.md are copied (rsync -a) into a
  FRESH scratch root; then ONE change is made in a copy:
  control = classical:    in the copy of the new kernel_axiom_audit.txt, the record line of blankReplay
                          "'TurmiteLean.Parity.blankReplay' depends on axioms: [propext]" becomes
                          "'TurmiteLean.Parity.blankReplay' depends on axioms: [Classical.choice]"
                          (an illicit classical witness selection in an operational definition);
  control = bound:        in the copy of the new theorem_statements.txt, in the printed statement of blankReplay_covers,
                          immediately after its premise line "  j % 2 = 1 →", the premise line
                          "returnTime blank blank_blockAligned.finiteRotorSupport j ≤ projectedStateBound (dedupCells D₀).length →"
                          (with the printer's qualifying prefixes) is inserted (an illicit bound on the input's own return);
  control = authenticity: in the copy of the new theorem_statements.txt, the printed signature of blankReplay is made to
                          take "(hR : RealisesArcs R blank i)" after its domain argument (an authenticity hypothesis among
                          the operational inputs);
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root>. The log is written to <out_file>. Expected: exit 1."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/blank_replay')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('classical', 'bound', 'authenticity'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('BlankReplayState', 'BlankReplayCorrespondence', 'BlankReplayCandidates',
                                                     'BlankReplayCoverage', 'BlankReplayObservation')]
rel_stmts = 'docs/m6_blank_replay_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_blank_replay_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_c2_criterion_evidence/theorem_statements.txt',
                   'docs/m6_c2_criterion_evidence/kernel_axiom_audit.txt', 'docs/m6_blank_replay_report.md']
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
if control == 'classical':
    old = "'TurmiteLean.Parity.blankReplay' depends on axioms: [propext]"
    k = [i for i, l in enumerate(lines) if l == old]
    assert len(k) == 1, k
    lines[k[0]] = "'TurmiteLean.Parity.blankReplay' depends on axioms: [Classical.choice]"
    what = f'record line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'an illicit classical witness selection (Classical.choice) in the operational definition blankReplay'
else:
    starts = [i for i, l in enumerate(lines) if l.startswith('@TurmiteLean.Parity.') or l.startswith('TurmiteLean.Parity.')]
    if control == 'bound':
        head_i = [i for i in starts if lines[i].startswith('TurmiteLean.Parity.blankReplay_covers :')]
        assert len(head_i) == 1, head_i
        a = head_i[0]; b = min(i for i in starts if i > a)
        k = [i for i in range(a, b) if lines[i] == '  j % 2 = 1 →']
        assert len(k) == 1, k
        ins = ('    TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned.finiteRotorSupport j ≤ '
               'TurmiteLean.Parity.projectedStateBound (TurmiteLean.Parity.dedupCells D₀).length →')
        lines.insert(k[0] + 1, ins)
        what = f'in the printed statement of blankReplay_covers, after the line "  j % 2 = 1 →", inserted: {ins.strip()}'
        meaning = 'an illicit bound on the input\'s own return (returnTime … j ≤ projectedStateBound …) as a premise of blankReplay_covers'
    else:
        old = 'TurmiteLean.Parity.blankReplay : (D₀ : List TurmiteLean.Cell) →'
        k = [i for i, l in enumerate(lines) if l == old]
        assert len(k) == 1, k
        lines[k[0]] = old + ' (hR : TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank i) →'
        what = f'printed signature line changed: {old!r} -> {lines[k[0]]!r}'
        meaning = 'an authenticity hypothesis (RealisesArcs R blank i) among the operational inputs of blankReplay'
copy.write_text('\n'.join(lines), encoding='utf-8')
env = dict(os.environ); env['CORRESPONDENCE_ROOT'] = str(NR)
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
for f in fails: head.append('  ' + f)
head.append('data files of the data root, sha256 unchanged by the control: ' + str(data_before == data_after))
for rr in rels: head.append(f'  {data_before[rr]}  {rr}' + ('' if data_before[rr] == data_after[rr] else '   CHANGED'))
head.append('----- checker output -----')
out_file.write_text('\n'.join(head) + '\n' + out, encoding='utf-8')
print('\n'.join(head[:9 + len(fails)]))
sys.exit(0 if (r.returncode == 1 and data_before == data_after and fails) else 2)
