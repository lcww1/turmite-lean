"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from docs/m6_c2_comparison_evidence/statement_correspondence_negative_control.py.

Usage: python3 -I statement_correspondence_negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the
  four new modules, the four reviewed C2 modules, the new evidence's theorem_statements.txt and kernel_axiom_audit.txt,
  the prior evidence's theorem_statements.txt and kernel_axiom_audit.txt, docs/m6_c2_comparison_report.md and
  docs/m6_c2_population_report.md (if present) are copied (rsync -a) into a FRESH scratch root; then ONE change is made
  in a copy:
  control = membership:  (mandatory) in the copy of the new theorem_statements.txt, the printed statement of
                         c2ReadsPi_pi_adjacent is replaced by the MEMBERSHIP form of the old theorem
                         (C2Read.pi n x v ∈ c2ReadsPi I k L → C2Read.piDom n x true ∈ c2ReadsPi I k L): membership is
                         not order, and must not pass the order check;
  control = gate:        (mandatory) in the copy of C2Population.lean, the exhausted arm of c2Population becomes
                         `| .exhausted s => .assembled (.exhausted s) (c2Receipts R (.exhausted s) fuel)` (an exhausted
                         observation triggering the replay and the comparisons);
  control = transcript:  (recommended) in the copy of C2Population.lean, C2Population.transcript becomes a
                         concatenation with the outcomes' copies of the observer transcript;
  control = ready:       (recommended) in the copy of C2Population.lean, C2Population.ready becomes true on
                         observationIncomplete (vacuous readiness of an exhausted observation);
  control = oddness:     (recommended) in the copy of the new theorem_statements.txt, the hypothesis `i % 2 = 1 →` of
                         the printed c2Survey_accepted_nonempty is removed (nonemptiness claimed for any input);
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root> (with CORRESPONDENCE_DRYRUN=1 only when the data root is
  not the repository). The log is written to <out_file>. Expected: checker exit 1 with the targeted check among the
  FAIL lines, the data root unchanged."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/c2_population')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
EXPECT = {'membership': 'membership is not order', 'gate': 'the exhausted arm is exactly',
          'transcript': 'C2Population.transcript: exactly the projection', 'ready': 'C2Population.ready: false on observationIncomplete',
          'oddness': 'c2Survey_accepted_nonempty: the oddness premise'}
assert control in EXPECT, control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('C2ReadOrder', 'C2Population', 'C2PopulationFuel', 'C2Coverage',
                                                       'C2Reads', 'C2Core', 'C2Compare', 'C2Correctness')]
rel_stmts = 'docs/m6_c2_population_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_c2_population_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_c2_comparison_evidence/theorem_statements.txt',
                   'docs/m6_c2_comparison_evidence/kernel_axiom_audit.txt', 'docs/m6_c2_comparison_report.md']
if (DATA / 'docs/m6_c2_population_report.md').exists():
    rels.append('docs/m6_c2_population_report.md')
for r in rels:
    (NR / r).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['rsync', '-a', str(DATA / r), str(NR / r)], check=True, cwd=str(S))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
data_before = {r: sha(DATA / r) for r in rels}
target = rel_stmts if control in ('membership', 'oddness') else 'TurmiteLean/Parity/C2Population.lean'
copy = NR / target
orig = copy.read_text(encoding='utf-8')
assert orig == (DATA / target).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
P = 'TurmiteLean.Parity.'
if control in ('membership', 'oddness'):
    lines = orig.split('\n')
    def head_index(name):
        k = [i for i, l in enumerate(lines) if l.startswith(P + name + ' :')]
        assert len(k) == 1, (name, k)
        return k[0]
    def block_end(a):
        b = a + 1
        while b < len(lines) and lines[b].startswith(' '):
            b += 1
        return b
    if control == 'membership':
        a = head_index('c2ReadsPi_pi_adjacent'); b = block_end(a)
        new = ['TurmiteLean.Parity.c2ReadsPi_pi_adjacent : ∀ (I : TurmiteLean.Parity.C2Reads) (k : Nat) (L : List TurmiteLean.Cell)',
               '  (n : Nat) (x : TurmiteLean.Cell) (v : TurmiteLean.Parity.Parity),',
               '  TurmiteLean.Parity.C2Read.pi n x v ∈ TurmiteLean.Parity.c2ReadsPi I k L →',
               '    TurmiteLean.Parity.C2Read.piDom n x true ∈ TurmiteLean.Parity.c2ReadsPi I k L']
        what = f'printed statement of c2ReadsPi_pi_adjacent replaced: {lines[a:b]!r} -> {new!r}'
        lines[a:b] = new
        meaning = 'the order theorem stated as MEMBERSHIP (the old co-membership conclusion): membership is not order'
    else:
        a = head_index('c2Survey_accepted_nonempty'); b = block_end(a)
        k = [i for i in range(a, b) if lines[i].strip() == 'i % 2 = 1 →']
        assert len(k) == 1, k
        what = f'in the printed statement of c2Survey_accepted_nonempty, the line {lines[k[0]]!r} removed'
        del lines[k[0]]
        meaning = 'nonemptiness claimed without the oddness premise (for an arbitrary, possibly even, input)'
    mutated = '\n'.join(lines)
else:
    if control == 'gate':
        old = '  | .exhausted s => .observationIncomplete s\n'
        new = '  | .exhausted s => .assembled (.exhausted s) (c2Receipts R (.exhausted s) fuel)\n'
        meaning = 'an exhausted observation triggering candidate replay and comparison reads (the gate removed)'
    elif control == 'transcript':
        old = 'def C2Population.transcript (p : C2Population) : List Query := p.observation.transcript\n'
        new = 'def C2Population.transcript (p : C2Population) : List Query :=\n  p.observation.transcript ++ p.outcomes.flatMap C2Outcome.transcript\n'
        meaning = 'the copies of the observer transcript inside the outcomes concatenated into the external transcript'
    else:
        old = '  | .observationIncomplete _ => false\n  | .assembled _ rs => rs.all (fun r => r.outcome.isDefinitive)\n'
        new = '  | .observationIncomplete _ => true\n  | .assembled _ rs => rs.all (fun r => r.outcome.isDefinitive)\n'
        meaning = 'an exhausted observation made ready (vacuous readiness)'
    assert orig.count(old) == 1, old
    mutated = orig.replace(old, new)
    what = f'source text {old!r} -> {new!r}'
copy.write_text(mutated, encoding='utf-8')
env = dict(os.environ); env['CORRESPONDENCE_ROOT'] = str(NR)
if not real: env['CORRESPONDENCE_DRYRUN'] = '1'
r = subprocess.run(['python3', '-I', str(checker)], env=env, capture_output=True, text=True, cwd=str(S))
out = r.stdout + r.stderr
data_after = {rr: sha(DATA / rr) for rr in rels}
fails = [l for l in out.splitlines() if l.startswith('FAIL')]
targeted = [l for l in fails if EXPECT[control] in l]
head = [f'Negative control ({control}) of statement_correspondence_check.py (the failure exit): the same, unchanged checker is run',
        'against a scratch copy of its data in which ONE illicit change was made. Nothing in the repository was mutated.',
        'time (GMT): ' + datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S'),
        f'data root: {DATA}', f'scratch root: {NR}',
        f'mutated file: {target} (scratch copy only); {what}', f'  meaning: {meaning}',
        f'checker: {checker} (sha256 {sha(checker)})',
        f'checker exit status: {r.returncode} (expected 1); FAIL lines: {len(fails)}; the targeted check '
        f'({EXPECT[control]!r}) among them: {bool(targeted)}']
for f in fails: head.append('  ' + f[:600])
head.append('data files of the data root, sha256 unchanged by the control: ' + str(data_before == data_after))
for rr in rels: head.append(f'  {data_before[rr]}  {rr}' + ('' if data_before[rr] == data_after[rr] else '   CHANGED'))
head.append('----- checker output -----')
out_file.write_text('\n'.join(head) + '\n' + out, encoding='utf-8')
print('\n'.join(head[:9 + len(fails)]))
sys.exit(0 if (r.returncode == 1 and data_before == data_after and targeted) else 2)
