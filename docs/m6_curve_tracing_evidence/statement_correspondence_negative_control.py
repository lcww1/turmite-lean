"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from the m6-blank-replay agent's statement_correspondence_negative_control.py.

Usage: python3 -I statement_correspondence_negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the six
  new modules, the reviewed ReplayTraversal.lean, the new evidence's theorem_statements.txt and kernel_axiom_audit.txt,
  the prior evidence's theorem_statements.txt and kernel_axiom_audit.txt and docs/m6_curve_tracing_report.md are copied
  (rsync -a) into a FRESH scratch root; then ONE change is made in a copy:
  control = classical:     in the copy of the new kernel_axiom_audit.txt, the record line of tablePipeline
                           "'TurmiteLean.Parity.tablePipeline' depends on axioms: [propext]" becomes
                           "'TurmiteLean.Parity.tablePipeline' depends on axioms: [propext, Classical.choice, Quot.sound]"
                           (an illicit classical decision inside an operational definition);
  control = restricted:    in the copy of the new theorem_statements.txt, the conclusion of the printed statement of
                           tableLapTable_symbols, the function equality
                           "tableSymbols (tableLapTable F (tableOriginTrace F fuel)) = lapSymbols (tableSymbols F)", is
                           replaced by the cover-restricted form
                           "∀ x ∈ tableLapCover F (tableOriginTrace F fuel), tableSymbols (tableLapTable F (tableOriginTrace
                           F fuel)) x = lapSymbols (tableSymbols F) x" (with the printer's qualifying prefixes) — equality
                           only on the listed cells;
  control = chosenperiod:  (optional) in the copy of the new theorem_statements.txt, the printed signature of
                           tablePipeline is made to take "(lap : Lap (tableSymbols F))" — a chosen period among the
                           operational inputs;
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root>. The log is written to <out_file>. Expected: exit 1."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/curve_tracing')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('classical', 'restricted', 'chosenperiod'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('SymbolTable', 'TableTrace', 'TableTraceCorrespondence', 'TableLap',
                                                     'TablePipeline', 'TableCandidateCurves', 'ReplayTraversal')]
rel_stmts = 'docs/m6_curve_tracing_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_curve_tracing_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_blank_replay_evidence/theorem_statements.txt',
                   'docs/m6_blank_replay_evidence/kernel_axiom_audit.txt', 'docs/m6_curve_tracing_report.md']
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
    old = "'TurmiteLean.Parity.tablePipeline' depends on axioms: [propext]"
    k = [i for i, l in enumerate(lines) if l == old]
    assert len(k) == 1, k
    lines[k[0]] = "'TurmiteLean.Parity.tablePipeline' depends on axioms: [propext, Classical.choice, Quot.sound]"
    what = f'record line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'an illicit classical decision (Classical.choice, Quot.sound) inside the operational definition tablePipeline'
elif control == 'restricted':
    head = 'TurmiteLean.Parity.tableLapTable_symbols : ∀ (F : TurmiteLean.Parity.SymbolTable) (fuel : Nat),'
    k = [i for i, l in enumerate(lines) if l == head]
    assert len(k) == 1, k
    a = k[0]
    old3 = '    TurmiteLean.Parity.tableSymbols (TurmiteLean.Parity.tableLapTable F (TurmiteLean.Parity.tableOriginTrace F fuel)) ='
    old4 = '      TurmiteLean.Parity.lapSymbols (TurmiteLean.Parity.tableSymbols F)'
    assert lines[a + 2] == old3 and lines[a + 3] == old4, (lines[a + 2], lines[a + 3])
    new = ['    ∀ x ∈ TurmiteLean.Parity.tableLapCover F (TurmiteLean.Parity.tableOriginTrace F fuel),',
           '      TurmiteLean.Parity.tableSymbols (TurmiteLean.Parity.tableLapTable F (TurmiteLean.Parity.tableOriginTrace F fuel)) x =',
           '        TurmiteLean.Parity.lapSymbols (TurmiteLean.Parity.tableSymbols F) x']
    lines[a + 2:a + 4] = new
    what = ('in the printed statement of tableLapTable_symbols, the function equality "tableSymbols (tableLapTable F (tableOriginTrace F fuel)) = '
            'lapSymbols (tableSymbols F)" replaced by "∀ x ∈ tableLapCover F (tableOriginTrace F fuel), tableSymbols (tableLapTable F '
            '(tableOriginTrace F fuel)) x = lapSymbols (tableSymbols F) x"')
    meaning = 'the full-field equality after the lap weakened to an equality on the listed cells only'
else:
    old = 'TurmiteLean.Parity.tablePipeline : TurmiteLean.Parity.SymbolTable → Nat → TurmiteLean.Parity.TablePipelineOutcome'
    k = [i for i, l in enumerate(lines) if l == old]
    assert len(k) == 1, k
    lines[k[0]] = ('TurmiteLean.Parity.tablePipeline : (F : TurmiteLean.Parity.SymbolTable) → '
                   '(lap : TurmiteLean.Parity.Lap (TurmiteLean.Parity.tableSymbols F)) → Nat → TurmiteLean.Parity.TablePipelineOutcome')
    what = f'printed signature line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'a chosen period (lap : Lap (tableSymbols F)) among the operational inputs of tablePipeline'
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
for f in fails: head.append('  ' + f[:600])
head.append('data files of the data root, sha256 unchanged by the control: ' + str(data_before == data_after))
for rr in rels: head.append(f'  {data_before[rr]}  {rr}' + ('' if data_before[rr] == data_after[rr] else '   CHANGED'))
head.append('----- checker output -----')
out_file.write_text('\n'.join(head) + '\n' + out, encoding='utf-8')
print('\n'.join(head[:9 + len(fails)]))
sys.exit(0 if (r.returncode == 1 and data_before == data_after and fails) else 2)
