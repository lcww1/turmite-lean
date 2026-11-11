"""Negative controls of statement_correspondence_check.py (m6-corner-avoidance). Adapted from the previous milestone's
driver. Each case mutates ONE item in a scratch COPY - a printed statement of theorem_statements.txt
(CORRESPONDENCE_STATEMENTS; the mutated block is written as one whitespace-normalised line) or, for d1_opposite, the
source of CornerCells.lean (CORRESPONDENCE_CELLS_SOURCE) - runs the checker against that copy with every other input
read from the root, and requires exit status 1 with the targeted FAIL lines; the sha256 of the root's evidence files
and of the four module sources is compared before and after (unchanged). Usage:
  python3 -I statement_correspondence_negative_control.py <case> <checker.py> <scratch copy path> <output file>
with CORRESPONDENCE_ROOT naming the root (default: the repository). Cases: d1_opposite, s3_pairs, s26_closing,
s26_oddness, s19_exists, s26_mod4."""
import os, re, sys, subprocess, hashlib
from pathlib import Path
case, checker, copy_path, out_path = sys.argv[1:5]
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
ev = root/'docs/m6_corner_avoidance_evidence'
MODS = ['CornerCells', 'CornerVisits', 'BlankReturnCorners', 'CornerAvoidance']
cells = root/'TurmiteLean/Parity/CornerCells.lean'
def tree_hash():
    h = hashlib.sha256()
    for p in sorted(ev.iterdir()):
        if p.is_file(): h.update(p.name.encode() + b' ' + hashlib.sha256(p.read_bytes()).hexdigest().encode() + b'\n')
    for m in MODS:
        h.update(m.encode() + b' ' + hashlib.sha256((root/f'TurmiteLean/Parity/{m}.lean').read_bytes()).hexdigest().encode() + b'\n')
    return h.hexdigest()
def norm(s):
    s = re.sub(r'\s+', ' ', s).strip()
    return s.replace('( ', '(').replace(' )', ')')
CASES = {
  'd1_opposite': ('SOURCE', 'IsCornerCell',
                  r'(def IsCornerCell \(D : Cell → Bool\) \(c : Cell\) : Prop :=\n  D c = true ∧ ∃ s t : Side, s ≠ t ∧ )s ≠ t\.opposite ∧ ',
                  r'\1', "[D1]'s source with `s ≠ t.opposite ∧ ` removed (adjacent, not opposite)",
                  ['FAIL  (b) [D1] source in CornerCells.lean = the section-9 text',
                   'FAIL  (b) [D1] source contains `s ≠ t ∧ s ≠ t.opposite`']),
  's3_pairs': ('PRINTED', 'isCornerCell_iff_pairs',
               r' ∨ D \(TurmiteLean\.neighbour c TurmiteLean\.Side\.west\) = false ∧ D \(TurmiteLean\.neighbour c TurmiteLean\.Side\.north\) = false\)',
               ')', 'printed [S3] with the west/north disjunct removed (all four pairs)',
               ['FAIL  (a) [S3] isCornerCell_iff_pairs', 'FAIL  (b) printed [S3]']),
  's26_closing': ('PRINTED', 'corner_avoidance', r'n < TurmiteLean\.Parity\.returnTime', 'n ≤ TurmiteLean.Parity.returnTime',
                  'printed [S26] with `n < returnTime` replaced by `n ≤ returnTime` (the closing arrival excluded)',
                  ['FAIL  (a) [S26] corner_avoidance', 'FAIL  (e) printed [S26] and [S27] carry']),
  's26_oddness': ('PRINTED', 'corner_avoidance', r'i < j → ', 'i < j → i % 2 = 1 → ',
                  'printed [S26] with an inserted `i % 2 = 1 →` (no oddness)',
                  ['FAIL  (a) [S26] corner_avoidance', 'FAIL  (h) no new printed statement and no non-comment source line',
                   'FAIL  (h) printed [S26] has exactly the hypotheses']),
  's19_exists': ('PRINTED', 'blank_corner_departureCount', r'∀ \(k : Nat\) \(c : TurmiteLean\.Cell\),', '∀ (k : Nat), ∃ c,',
                 'printed [S19] with its universal cell replaced by an existential `∃ c` (prescribed cell)',
                 ['FAIL  (a) [S19] blank_corner_departureCount', 'FAIL  (c) printed S7, S8, S9, S10, S11, S16, S19',
                  'FAIL  (c) none of the twenty-eight printed statements contains `∃ c`']),
  's26_mod4': ('PRINTED', 'corner_avoidance', r'\) c = 0 ∧', ') c % 4 = 0 ∧',
               'printed [S26] with `c = 0` replaced by `c % 4 = 0` (natural counts)',
               ['FAIL  (a) [S26] corner_avoidance', 'FAIL  (e) printed [S26] and [S27] carry',
                'FAIL  (g) none of printed [S12], [S19], [S24]-[S27] contains `% 4`']),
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
    new_blk, k = re.subn(pat, rep, norm(blk), count=1)
    assert k == 1 and new_blk != norm(blk), ('mutation did not apply', case)
    mutated = '\n'.join(lines[:start[0]] + [new_blk] + lines[end:])
    env['CORRESPONDENCE_STATEMENTS'] = copy_path
else:
    src = cells.read_text(encoding='utf-8')
    mutated, k = re.subn(pat, rep, src, count=1)
    assert k == 1 and mutated != src, ('mutation did not apply', case)
    m0 = re.search(r'(?ms)^def IsCornerCell.*?(?=\n\n)', src); m1 = re.search(r'(?ms)^def IsCornerCell.*?(?=\n\n)', mutated)
    blk, new_blk = m0.group(0), m1.group(0)
    env['CORRESPONDENCE_CELLS_SOURCE'] = copy_path
before = tree_hash()
Path(copy_path).write_text(mutated, encoding='utf-8')
r = subprocess.run([sys.executable, '-I', checker], env=env, capture_output=True, text=True)
after = tree_hash()
hit = [e for e in expected if any(l.startswith(e) for l in r.stdout.splitlines())]
good = r.returncode == 1 and hit == expected and before == after
head = [f'negative control {case}: {what}',
        f'mutated {"block of " + name if kind == "PRINTED" else "definition " + name + " in a copy of CornerCells.lean"} (scratch copy {Path(copy_path).name}):',
        blk, '--- became ---', new_blk,
        f'checker exit status: {r.returncode} (expected 1)',
        f'targeted FAIL lines found: {hit} (expected {expected})',
        f'evidence files and module sources of the root unchanged (sha256 of the listing before/after): {before == after} ({after[:16]})',
        f'VERDICT: {"PASS (the checker rejects the mutation)" if good else "FAIL"}', '--- checker output ---']
Path(out_path).write_text('\n'.join(head) + '\n' + r.stdout + r.stderr, encoding='utf-8')
print('\n'.join(head[-5:]))
sys.exit(0 if good else 1)
