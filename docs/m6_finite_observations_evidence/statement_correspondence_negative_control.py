"""Negative controls of the failure-exiting correspondence checker: mutate ONE item in a scratch copy of the data
(never the repository, never the checker) and run the unchanged checker against the scratch root.

Usage: python3 -I negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch test root for a dry run);
  the three new modules, the reviewed TracingQueries.lean, the new evidence's theorem_statements.txt and
  determination_properties_print.txt and the prior evidence's theorem_statements.txt are copied (rsync -a) from there
  into a FRESH scratch root; then
  control = data:   in the copy of the new theorem_statements.txt, in the printed statement of the full-oracle theorem
                    observed_oracles_eq, the three printed lines of the agreement hypothesis
                    "(∀ (q : Query), q ∈ (observation R o ov fuel).transcript → Query.AgreesWith R o' ov' q) →" are
                    replaced by the single line "(∀ (c : { c // ¬R.Material c }), o' c = o c) →" — an illicit
                    global-oracle-equality premise in place of agreement on the finite transcript;
  control = source: in the copy of DeterminationEquivalence.lean, inside the definition of
                    DeterminedByFiniteObservations, "q.AgreesWith R o₂ ov₂" is replaced by "∀ c, o₁ c = o₂ c" —
                    agreement on the finite list replaced by equality of the whole rotor functions;
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root>. The log is written to <out_file>."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/finite_observations')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('data', 'source'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('Observation', 'ObservationCorrectness', 'DeterminationEquivalence', 'TracingQueries')]
rel_prior = 'docs/m6_lawful_exploration_evidence/theorem_statements.txt'
rel_stmts = 'docs/m6_finite_observations_evidence/theorem_statements.txt'
rel_print = 'docs/m6_finite_observations_evidence/determination_properties_print.txt'
rels = rel_mods + [rel_prior, rel_stmts, rel_print]
for r in rels:
    (NR / r).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['rsync', '-a', str(DATA / r), str(NR / r)], check=True, cwd=str(S))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
data_before = {r: sha(DATA / r) for r in rels}
if control == 'data':
    rel = rel_stmts
    copy = NR / rel
    orig = copy.read_text(encoding='utf-8')
    assert orig == (DATA / rel).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
    lines = orig.split('\n')
    starts = [i for i, l in enumerate(lines) if l.startswith('@TurmiteLean.Parity.') or l.startswith('TurmiteLean.Parity.')]
    head_i = [i for i in starts if lines[i].startswith('TurmiteLean.Parity.observed_oracles_eq :')]
    assert len(head_i) == 1, head_i
    a = head_i[0]; b = min(i for i in starts if i > a)
    old = ['                (∀ (q : TurmiteLean.Parity.Query),',
           '                    q ∈ (TurmiteLean.Parity.observation R o ov fuel).transcript →',
           "                      TurmiteLean.Parity.Query.AgreesWith R o' ov' q) →"]
    new = ["                (∀ (c : { c // ¬R.Material c }), o' c = o c) →"]
    k = [i for i in range(a, b) if lines[i:i + 3] == old]
    assert len(k) == 1, k
    k = k[0]
    lines[k:k + 3] = new
    copy.write_text('\n'.join(lines), encoding='utf-8')
    what = (f'mutated file: {rel} (scratch copy only); one statement (observed_oracles_eq), {len(old)} printed lines '
            f'replaced by {len(new)}')
    meaning = "(the full-oracle theorem's agreement on the finite transcript is replaced by an illicit global-oracle-equality premise)"
else:
    rel = 'TurmiteLean/Parity/DeterminationEquivalence.lean'
    copy = NR / rel
    orig = copy.read_text(encoding='utf-8')
    assert orig == (DATA / rel).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
    start = orig.index('def DeterminedByFiniteObservations : Prop :=')
    end = orig.index('\n\n', start)
    defn = orig[start:end]
    assert defn.count('q.AgreesWith R o₂ ov₂') == 1 and orig.count('q.AgreesWith R o₂ ov₂') == 1
    old = ['q.AgreesWith R o₂ ov₂']; new = ['∀ c, o₁ c = o₂ c']
    copy.write_text(orig[:start] + defn.replace(old[0], new[0]) + orig[end:], encoding='utf-8')
    what = (f'mutated file: {rel} (scratch copy only); inside the definition of DeterminedByFiniteObservations, '
            f'"{old[0]}" replaced by "{new[0]}"')
    meaning = '((b)_R: agreement on the finite list replaced by equality of the whole rotor functions)'
mutated = copy.read_text(encoding='utf-8')
env = dict(os.environ); env['CORRESPONDENCE_ROOT'] = str(NR)
cmd = ['python3', '-I', str(checker)]
r = subprocess.run(cmd, env=env, capture_output=True, text=True, cwd=str(S))
out = r.stdout + r.stderr
data_after = {rr: sha(DATA / rr) for rr in rels}
head = [
    f'Negative control ({control}) of statement_correspondence_check.py (the failure exit): the same, unchanged checker is run',
    'against a scratch copy of its data in which ONE item was altered. Nothing in the repository was mutated.',
    f'time (GMT): {datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S")}',
    f'scratch root: {NR}',
    'data copied (rsync -a) at their relative paths: ' + ', '.join(rels),
    what,
    '  before:', *['    ' + l for l in old],
    '  after:', *['    ' + l for l in new],
    '  ' + meaning,
    f'sha256 of the scratch copy before / after the mutation: {hashlib.sha256(orig.encode()).hexdigest()} / {sha(copy)}',
    f'sha256 of the data files before / after the control unchanged: {data_before == data_after} '
    f'(the mutated file\'s data sha256: {data_before[rel]} / {data_after[rel]})',
    f'command: CORRESPONDENCE_ROOT={NR} python3 -I {checker}',
    'expected: at least one FAIL line, the failure summary SOME CORRESPONDENCE CHECK FAILED, exit status 1',
    '--- complete output of the checker ---',
]
fails = [l for l in out.splitlines() if l.startswith('FAIL  ')]
tail = ['--- end of output ---',
        f'FAIL lines: {len(fails)}; PASS lines: {sum(1 for l in out.splitlines() if l.startswith("PASS  "))}',
        f'exit: {r.returncode}']
text = '\n'.join(head) + '\n' + out + ('' if out.endswith('\n') else '\n') + '\n'.join(tail) + '\n'
out_file.write_text(text, encoding='utf-8')
print(text)
good = r.returncode == 1 and len(fails) >= 1 and 'SOME CORRESPONDENCE CHECK FAILED' in out and data_before == data_after
sys.exit(0 if good else 1)
