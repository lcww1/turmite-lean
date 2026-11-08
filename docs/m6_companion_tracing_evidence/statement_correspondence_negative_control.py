"""Negative controls of the failure-exiting correspondence checker: ONE illicit change is made in a scratch copy of
the data (never the repository, never the checker) and the unchanged checker is run against the scratch root.
Adapted from docs/m6_curve_tracing_evidence/statement_correspondence_negative_control.py.

Usage: python3 -I statement_correspondence_negative_control.py <data_root> <checker> <out_file> <control>
  data_root: where the genuine data live (the repository for the real controls; a scratch root for a dry run); the six
  new modules, the reviewed PrefixOutputs.lean and ReplayTraversal.lean, the new evidence's theorem_statements.txt and
  kernel_axiom_audit.txt, the prior evidence's theorem_statements.txt and kernel_axiom_audit.txt and
  docs/m6_companion_tracing_report.md (if present) are copied (rsync -a) into a FRESH scratch root; then ONE change is made
  in a copy:
  control = classical:     (mandatory) in the copy of the new kernel_axiom_audit.txt, the record line
                           "'TurmiteLean.Parity.tableFossilPipeline' depends on axioms: [propext]" becomes
                           "'TurmiteLean.Parity.tableFossilPipeline' depends on axioms: [propext, Classical.choice, Quot.sound]"
                           (an illicit classical decision inside an operational definition);
  control = onedirection:  (mandatory) in the copy of the new theorem_statements.txt, the printed statement of
                           tableFossilPipeline_piDom has its "x ∈ pi ↔ (… stageRecord …).erase.PiDom x" replaced by
                           "x ∈ pi → (… stageRecord …).erase.PiDom x" (soundness without completeness);
  control = chosenperiod:  (recommended) in the copy of the new theorem_statements.txt, the printed signature of
                           tableSites is made to take "(L : CurvePeriod (tiling (tableSymbols F)) axisEdge)" — a chosen
                           period among the operational inputs;
  control = timestamp:     (recommended) in the copy of the new theorem_statements.txt, in the printed statement of
                           candidate_fossils, the fossil-arcs conjunct's "lapIter (j + 1) blank" (both occurrences) is
                           replaced by "lapIter j blank" — the wrong timestamp;
  and the checker runs with CORRESPONDENCE_ROOT=<scratch root>. The log is written to <out_file>. Expected: exit 1."""
import hashlib, os, subprocess, sys, datetime
from pathlib import Path
S = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/companion_tracing')
DATA = Path(sys.argv[1]); checker = Path(sys.argv[2]); out_file = Path(sys.argv[3]); control = sys.argv[4]
assert control in ('classical', 'onedirection', 'chosenperiod', 'timestamp'), control
real = DATA == Path('/Users/liamwelsh/Claude/turmite-lean')
NR = S / (f'negroot_{control}' if real else f'negroot_{control}_dryrun')
assert not NR.exists(), f'{NR} exists already'
rel_mods = [f'TurmiteLean/Parity/{m}.lean' for m in ('TableSites', 'TableComponentTrace', 'TableCompanionCollection',
                                                     'TableCompanions', 'TableFossils', 'TableCandidateFossils',
                                                     'PrefixOutputs', 'ReplayTraversal')]
rel_stmts = 'docs/m6_companion_tracing_evidence/theorem_statements.txt'
rel_audit = 'docs/m6_companion_tracing_evidence/kernel_axiom_audit.txt'
rels = rel_mods + [rel_stmts, rel_audit, 'docs/m6_curve_tracing_evidence/theorem_statements.txt',
                   'docs/m6_curve_tracing_evidence/kernel_axiom_audit.txt']
if (DATA / 'docs/m6_companion_tracing_report.md').exists():
    rels.append('docs/m6_companion_tracing_report.md')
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
if control == 'classical':
    old = "'TurmiteLean.Parity.tableFossilPipeline' depends on axioms: [propext]"
    k = [i for i, l in enumerate(lines) if l == old]
    assert len(k) == 1, k
    lines[k[0]] = "'TurmiteLean.Parity.tableFossilPipeline' depends on axioms: [propext, Classical.choice, Quot.sound]"
    what = f'record line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'an illicit classical decision (Classical.choice, Quot.sound) inside the operational definition tableFossilPipeline'
elif control == 'onedirection':
    a = head_index('tableFossilPipeline_piDom'); b = block_end(a)
    old = '      x ∈ pi ↔ (TurmiteLean.Parity.stageRecord (TurmiteLean.Parity.tableSymbols F) V).erase.PiDom x'
    k = [i for i in range(a, b) if lines[i] == old]
    assert len(k) == 1, k
    lines[k[0]] = old.replace(' ↔ ', ' → ')
    what = f'in the printed statement of tableFossilPipeline_piDom, line changed: {old!r} -> {lines[k[0]]!r}'
    meaning = 'the exact Π equivalence weakened to one direction (soundness without completeness)'
elif control == 'chosenperiod':
    a = head_index('tableSites'); b = block_end(a)
    assert b - a == 2 and lines[a] == 'TurmiteLean.Parity.tableSites : TurmiteLean.Parity.SymbolTable →' \
        and lines[a + 1] == '  TurmiteLean.Parity.ReplayResult → List (TurmiteLean.Cell × TurmiteLean.Side)', lines[a:b]
    new = ['TurmiteLean.Parity.tableSites : (F : TurmiteLean.Parity.SymbolTable) →',
           '  (L : TurmiteLean.Parity.CurvePeriod (TurmiteLean.Parity.tiling (TurmiteLean.Parity.tableSymbols F)) TurmiteLean.Parity.axisEdge) →',
           '    TurmiteLean.Parity.ReplayResult → List (TurmiteLean.Cell × TurmiteLean.Side)']
    what = f'printed signature of tableSites changed: {lines[a:b]!r} -> {new!r}'
    lines[a:b] = new
    meaning = 'a chosen period (L : CurvePeriod (tiling (tableSymbols F)) axisEdge) among the operational inputs of tableSites'
else:
    a = head_index('candidate_fossils'); b = block_end(a)
    k = [i for i in range(a, b) if lines[i].strip() == 'a ∈ TurmiteLean.Parity.tableCompanionArcs rs ↔']
    assert len(k) == 2, k
    first = k[0]
    tgt = [i for i in range(first, first + 6) if 'TurmiteLean.Parity.lapIter (j + 1) TurmiteLean.Parity.blank' in lines[i]]
    assert len(tgt) == 2 and lines[first + 1].strip() == 'TurmiteLean.Parity.arcsOf', (tgt, lines[first:first + 6])
    olds = [lines[i] for i in tgt]
    for i in tgt:
        lines[i] = lines[i].replace('TurmiteLean.Parity.lapIter (j + 1) TurmiteLean.Parity.blank', 'TurmiteLean.Parity.lapIter j TurmiteLean.Parity.blank')
    what = f'in the printed statement of candidate_fossils, the fossil-arcs conjunct lines {olds!r} -> {[lines[i] for i in tgt]!r}'
    meaning = 'the fossil arcs stated at the wrong timestamp (stage j instead of j + 1)'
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
