"""Negative controls of statement_correspondence_check.py (m6-permitted-data-bridge). Each case mutates ONE item in a
scratch COPY - a printed statement of theorem_statements.txt (CORRESPONDENCE_STATEMENTS) or, for d1_erase, the source of
ReturnDataBridge.lean (CORRESPONDENCE_BRIDGE_SOURCE) - runs the checker against that copy with every other input read
from the root, and requires exit status 1 with the targeted FAIL lines; the sha256 of the root's evidence files and
of the bridge module source is compared before and after (unchanged). Usage:
  python3 -I statement_correspondence_negative_control.py <case> <checker.py> <scratch copy path> <output file>
with CORRESPONDENCE_ROOT naming the root (default: the repository). Cases: d1_erase, s4_oddness, s4_query, s13_arrow,
s14_noorder, s9_forall."""
import os, re, sys, subprocess, hashlib
from pathlib import Path
case, checker, copy_path, out_path = sys.argv[1:5]
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
ev = root/'docs/m6_permitted_data_bridge_evidence'
bridge = root/'TurmiteLean/Parity/ReturnDataBridge.lean'
def tree_hash():
    h = hashlib.sha256()
    for p in sorted(ev.iterdir()):
        if p.is_file(): h.update(p.name.encode() + b' ' + hashlib.sha256(p.read_bytes()).hexdigest().encode() + b'\n')
    h.update(b'bridge ' + hashlib.sha256(bridge.read_bytes()).hexdigest().encode())
    return h.hexdigest()
CASES = {
  'd1_erase': ('SOURCE', 'BlankReturnDataEq',
               r'(def BlankReturnDataEq \(i j : Nat\) : Prop :=\n(?:.*\n){2})  stageRecord \(lapIter i blank\) \(visitedIter i blank emptyVisited\) =\n'
               r'    stageRecord \(lapIter j blank\) \(visitedIter j blank emptyVisited\)',
               r'\1  (stageRecord (lapIter i blank) (visitedIter i blank emptyVisited)).erase =\n'
               r'    (stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)).erase',
               "[D1]'s source with the record conjunct replaced by an `.erase` equality (complete record equality)",
               ['FAIL  (b) [D1] source in ReturnDataBridge.lean = the section-9 text', 'FAIL  (b) [D1] conjuncts:',
                'FAIL  (b) [D1] has no `.erase`']),
  's4_oddness': ('PRINTED', 'blankReturnDataEq_of_package', r'TurmiteLean\.Parity\.RealisesArcs R TurmiteLean\.Parity\.blank i →',
                 'i % 2 = 1 → TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank i →',
                 'printed [S4] with an inserted `i % 2 = 1 →` (no oddness in the bridge)',
                 ['FAIL  (a) [S4] blankReturnDataEq_of_package', 'FAIL  (d) printed [S4]', 'FAIL  (e) no printed statement of ReturnDataBridge.lean']),
  's4_query': ('PRINTED', 'blankReturnDataEq_of_package', r'\(∀ \(c : \{ c // ¬R\.Material c \}\), o₁ c = o₂ c\) →',
               '(∀ (q : TurmiteLean.Parity.Query), q ∈ Q → q.AgreesWith R o₂ ov₂) →',
               'printed [S4] with the rotor agreement antecedent replaced by a Query-list agreement (full-function agreement)',
               ['FAIL  (a) [S4] blankReturnDataEq_of_package', 'FAIL  (d) printed [S4]', 'FAIL  (d) no printed statement of the bridge module mentions']),
  's13_arrow': ('PRINTED', 'determinedByData_iff_oddBlankReturnDataInjective', r'↔', '→',
                'printed [S13] with `↔` replaced by `→` (both directions of COR-DET)',
                ['FAIL  (a) [S13] determinedByData_iff_oddBlankReturnDataInjective', 'FAIL  (i) printed [S13]']),
  's14_noorder': ('PRINTED', 'not_determinedByData_iff_collision', r'i < j ∧ ', '',
                  'printed [S14] with `i < j ∧` removed (the ordered pair)',
                  ['FAIL  (a) [S14] not_determinedByData_iff_collision', 'FAIL  (i) printed [S14]']),
  's9_forall': ('PRINTED', 'collision_label_witness', r'∃ e,', '∀ (e : LatticeHalfEdge),',
                'printed [S9] with `∃ e` replaced by `∀ (e : LatticeHalfEdge)` (the existential half-edge)',
                ['FAIL  (a) [S9] collision_label_witness', 'FAIL  (h) printed [S9]',
                 'FAIL  (h) no new printed statement contains a universal half-edge binder']),
}
kind, name, pat, rep, what, expected = CASES[case]
env = dict(os.environ); env.pop('CORRESPONDENCE_DRYRUN', None)
if kind == 'PRINTED':
    src = (ev/'theorem_statements.txt').read_text(encoding='utf-8')
    lines = src.split('\n')
    start = [i for i, l in enumerate(lines) if re.match(r'^@?TurmiteLean\.Parity\.' + re.escape(name) + r' :', l)]
    assert len(start) == 1, (name, start)
    end = start[0] + 1
    while end < len(lines) and lines[end].startswith(' '): end += 1
    blk = '\n'.join(lines[start[0]:end])
    new_blk, k = re.subn(pat, rep, blk, count=1)
    assert k == 1 and new_blk != blk, ('mutation did not apply', case)
    mutated = '\n'.join(lines[:start[0]] + new_blk.split('\n') + lines[end:])
    env['CORRESPONDENCE_STATEMENTS'] = copy_path
else:
    src = bridge.read_text(encoding='utf-8')
    mutated, k = re.subn(pat, rep, src, count=1)
    assert k == 1 and mutated != src, ('mutation did not apply', case)
    m0 = re.search(r'(?ms)^def BlankReturnDataEq.*?(?=\n\n)', src); m1 = re.search(r'(?ms)^def BlankReturnDataEq.*?(?=\n\n)', mutated)
    blk, new_blk = m0.group(0), m1.group(0)
    env['CORRESPONDENCE_BRIDGE_SOURCE'] = copy_path
before = tree_hash()
Path(copy_path).write_text(mutated, encoding='utf-8')
r = subprocess.run([sys.executable, '-I', checker], env=env, capture_output=True, text=True)
after = tree_hash()
hit = [e for e in expected if any(l.startswith(e) for l in r.stdout.splitlines())]
good = r.returncode == 1 and hit == expected and before == after
head = [f'negative control {case}: {what}',
        f'mutated {"block of " + name if kind == "PRINTED" else "definition " + name + " in a copy of ReturnDataBridge.lean"} (scratch copy {copy_path}):',
        blk, '--- became ---', new_blk,
        f'checker exit status: {r.returncode} (expected 1)',
        f'targeted FAIL lines found: {hit} (expected {expected})',
        f'evidence files and bridge source of the root unchanged (sha256 of the listing before/after): {before == after} ({after[:16]})',
        f'VERDICT: {"PASS (the checker rejects the mutation)" if good else "FAIL"}', '--- checker output ---']
Path(out_path).write_text('\n'.join(head) + '\n' + r.stdout + r.stderr, encoding='utf-8')
print('\n'.join(head[-4:]))
sys.exit(0 if good else 1)
