"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from docs/m6_c2_labels_evidence/statement_correspondence_negative_control.py.

Usage: python3 -I statement_correspondence_negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the
  five new modules, the reviewed sources the checker hashes, the new evidence's theorem_statements.txt and
  kernel_axiom_audit.txt, the prior evidence's theorem_statements.txt and kernel_axiom_audit.txt,
  docs/m6_c2_labels_report.md and docs/m6_c2_recovery_report.md (if present) are copied (rsync -a) into a FRESH
  scratch root; then ONE change is made in a copy:
  control = select:  (mandatory) in the copy of C2Selector.lean, the singleton arm of C2LabelReadout.selectSingleton is
                     replaced by `| .complete _ _ (v :: _) => some v` (a value chosen from a list of two or more labels,
                     e.g. from [0, 1]);
  control = last:    (mandatory) in the copy of C2SearchAccount.lean, the body of C2SearchResult.transcript is replaced by
                     the LAST attempt's transcript (`match s.attempts.getLast? with | some a => a.readout.transcript |
                     none => []`);
  control = iff:     (mandatory) in the copy of the new theorem_statements.txt, the `↔` of the printed
                     determinedByData_iff_c2EventualRecovery is replaced by `→` (one direction only);
  control = sound:   (recommended) in the copy of the new theorem_statements.txt, a `DeterminedByData →` hypothesis is
                     inserted into the printed c2Recover_sound (soundness made conditional on determination);
  control = reeval:  (recommended) in the copy of C2Search.lean, the `.found` arm of c2LabelSearch re-evaluates a trial
                     after the stop (`| .found atts f r => let r' := c2LabelSurvey R o ov e (limit + 1); .found atts f r'`);
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root> (with CORRESPONDENCE_DRYRUN=1 only when the data root is
  not the repository). The log is written to <out_file>. Expected: checker exit 1 with the targeted check among the
  FAIL lines, the data root unchanged."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/c2_recovery')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
EXPECT = {'select': "singleton-only selection: C2LabelReadout.selectSingleton's source",
          'last': "multi-attempt transcripts: C2SearchResult.transcript's source",
          'iff': 'both directions: printed determinedByData_iff_c2EventualRecovery',
          'sound': 'unconditional soundness: printed c2Recover_sound',
          'reeval': "no evaluation after the stop: c2LabelSearch's `.found` arm"}
assert control in EXPECT, control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in (
    'C2Selector', 'C2Search', 'C2SearchAccount', 'C2SearchCorrectness', 'C2RecoveryEquivalence', 'C2Labels', 'C2LabelHistory',
    'C2LabelCorrespondence', 'C2LabelDetermination', 'C2Population', 'C2PopulationFuel', 'C2Coverage', 'DeterminationEquivalence',
    'BoundedLabels', 'Observation', 'ObservationCorrectness', 'ExplorationInvariants', 'TracingQueries')]
rel_stmts = 'docs/m6_c2_recovery_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_c2_recovery_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_c2_labels_evidence/theorem_statements.txt',
                   'docs/m6_c2_labels_evidence/kernel_axiom_audit.txt', 'docs/m6_c2_labels_report.md']
if (DATA / 'docs/m6_c2_recovery_report.md').exists():
    rels.append('docs/m6_c2_recovery_report.md')
for r in rels:
    (NR / r).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['rsync', '-a', str(DATA / r), str(NR / r)], check=True, cwd=str(S))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
data_before = {r: sha(DATA / r) for r in rels}
target = {'select': 'TurmiteLean/Parity/C2Selector.lean', 'last': 'TurmiteLean/Parity/C2SearchAccount.lean',
          'iff': rel_stmts, 'sound': rel_stmts, 'reeval': 'TurmiteLean/Parity/C2Search.lean'}[control]
copy = NR / target
orig = copy.read_text(encoding='utf-8')
assert orig == (DATA / target).read_text(encoding='utf-8'), 'scratch copy differs from the data before the mutation'
P = 'TurmiteLean.Parity.'
if control in ('iff', 'sound'):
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
    if control == 'iff':
        a = head_index('determinedByData_iff_c2EventualRecovery'); b = block_end(a)
        k = [i for i in range(a, b) if '↔' in lines[i]]
        assert len(k) == 1 and lines[k[0]].count('↔') == 1, k
        what = f'in the printed statement of determinedByData_iff_c2EventualRecovery, the line {lines[k[0]]!r} gets → in place of ↔'
        lines[k[0]] = lines[k[0]].replace('↔', '→')
        meaning = 'the recovery equivalence stated in ONE direction only (determination implies recovery, no converse)'
    else:
        a = head_index('c2Recover_sound'); b = block_end(a)
        k = [i for i in range(a, b) if lines[i].strip() == 'i % 2 = 1 →']
        assert len(k) == 1, k
        ind = lines[k[0]][:len(lines[k[0]]) - len(lines[k[0]].lstrip())]
        new_line = ind + 'TurmiteLean.Parity.DeterminedByData →'
        what = f'in the printed statement of c2Recover_sound, the line {new_line!r} inserted before {lines[k[0]].strip()!r}'
        lines.insert(k[0], new_line)
        meaning = 'the soundness of a returned value made conditional on the global determination hypothesis'
    mutated = '\n'.join(lines)
else:
    if control == 'select':
        old = '  | .complete _ _ [v] => some v\n'
        new = '  | .complete _ _ (v :: _) => some v\n'
        meaning = 'a value chosen from the head of any nonempty completed label list (in particular from [0, 1])'
    elif control == 'last':
        old = '  (s.attempts.map (fun a => a.readout.transcript)).flatten\n'
        new = '  match s.attempts.getLast? with\n  | some a => a.readout.transcript\n  | none => []\n'
        meaning = 'the whole-search footprint replaced by the final attempt\'s transcript alone'
    else:
        old = '    | .found atts f r => .found atts f r\n'
        new = "    | .found atts f r => let r' := c2LabelSurvey R o ov e (limit + 1); .found atts f r'\n"
        meaning = 'a trial evaluated after the stop (the completed search re-reads a readout at the next trial fuel)'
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
print('\n'.join(head[:9]))
sys.exit(0 if (r.returncode == 1 and targeted and data_before == data_after) else 1)
