"""Negative controls of the failure-exiting correspondence checker: insert ONE illicit premise into the printed
statement of candidateCriterion_reverse in a scratch copy of the data (never the repository, never the checker) and
run the unchanged checker against the scratch root.

Usage: python3 -I negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the four
  new modules, the new evidence's theorem_statements.txt and appendix_c_conformance.txt, the prior evidence's
  theorem_statements.txt, docs/m6_finite_reduction_audit_report.md and docs/m6_current_data_determination_report.md are
  copied (rsync -a) into a FRESH scratch root; then, in the copy of the new theorem_statements.txt, in the printed
  statement of candidateCriterion_reverse, immediately before its conclusion line
  "TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank j ∧", ONE premise line is inserted:
  control = realises: "TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank j →"
                      (an illicit candidate-realisation premise in the reverse C2 direction);
  control = rotor:    "(∀ (x : TurmiteLean.Cell), TurmiteLean.Parity.rotorOf (TurmiteLean.Parity.lapIter j TurmiteLean.Parity.blank x) =
                      TurmiteLean.Parity.rotorOf (TurmiteLean.Parity.lapIter i TurmiteLean.Parity.blank x)) →"
                      (an illicit global-rotor-equality premise);
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root>. The log is written to <out_file>. Expected: exit 1."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/c2_criterion')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('realises', 'rotor'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('StageCongruence', 'CandidateCriterion', 'CriterionFinite', 'CriterionObservation')]
rel_stmts = 'docs/m6_c2_criterion_evidence/theorem_statements.txt'
rels = rel_mods + [rel_stmts, 'docs/m6_c2_criterion_evidence/appendix_c_conformance.txt',
                   'docs/m6_finite_observations_evidence/theorem_statements.txt', 'docs/m6_finite_reduction_audit_report.md',
                   'docs/m6_current_data_determination_report.md']
for r in rels:
    (NR / r).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['rsync', '-a', str(DATA / r), str(NR / r)], check=True, cwd=str(S))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
data_before = {r: sha(DATA / r) for r in rels}
copy = NR / rel_stmts
orig = copy.read_text(encoding='utf-8')
assert orig == (DATA / rel_stmts).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
lines = orig.split('\n')
starts = [i for i, l in enumerate(lines) if l.startswith('@TurmiteLean.Parity.') or l.startswith('TurmiteLean.Parity.')]
head_i = [i for i in starts if lines[i].startswith('TurmiteLean.Parity.candidateCriterion_reverse :')]
assert len(head_i) == 1, head_i
a = head_i[0]; b = min(i for i in starts if i > a)
concl = '                TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank j ∧'
k = [i for i in range(a, b) if lines[i] == concl]
assert len(k) == 1, k
ins = {'realises': '                TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank j →',
       'rotor': '                (∀ (x : TurmiteLean.Cell), TurmiteLean.Parity.rotorOf (TurmiteLean.Parity.lapIter j TurmiteLean.Parity.blank x) = '
                'TurmiteLean.Parity.rotorOf (TurmiteLean.Parity.lapIter i TurmiteLean.Parity.blank x)) →'}[control]
lines.insert(k[0], ins)
copy.write_text('\n'.join(lines), encoding='utf-8')
meaning = {'realises': 'an illicit candidate-realisation premise (RealisesArcs R blank j) in the reverse C2 direction',
           'rotor': 'an illicit global-rotor-equality premise (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) in the reverse C2 direction'}[control]
env = dict(os.environ); env['CORRESPONDENCE_ROOT'] = str(NR)
r = subprocess.run(['python3', '-I', str(checker)], env=env, capture_output=True, text=True, cwd=str(S))
out = r.stdout + r.stderr
data_after = {rr: sha(DATA / rr) for rr in rels}
fails = [l for l in out.splitlines() if l.startswith('FAIL')]
head = [f'Negative control ({control}) of statement_correspondence_check.py (the failure exit): the same, unchanged checker is run',
        'against a scratch copy of its data in which ONE printed premise was inserted. Nothing in the repository was mutated.',
        'time (GMT): ' + datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S'),
        f'data root: {DATA}', f'scratch root: {NR}',
        f'mutated file: {rel_stmts} (scratch copy only); in the printed statement of candidateCriterion_reverse, one line inserted',
        f'  immediately before its conclusion line ({concl.strip()}):', f'  {ins.strip()}', f'  meaning: {meaning}',
        f'checker: {checker} (sha256 {sha(checker)})',
        f'checker exit status: {r.returncode} (expected 1); FAIL lines: {len(fails)}']
for f in fails: head.append('  ' + f)
head.append('data files of the data root, sha256 unchanged by the control: ' + str(data_before == data_after))
for rr in rels: head.append(f'  {data_before[rr]}  {rr}' + ('' if data_before[rr] == data_after[rr] else '   CHANGED'))
head.append('----- checker output -----')
out_file.write_text('\n'.join(head) + '\n' + out, encoding='utf-8')
print('\n'.join(head[:12 + len(fails)]))
sys.exit(0 if (r.returncode == 1 and data_before == data_after and fails) else 2)
