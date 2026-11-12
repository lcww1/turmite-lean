"""Negative controls of statement_correspondence_check.py (m6-confined-duration). Adapted from the previous
milestone's driver. Each case mutates ONE item in a scratch COPY - a printed statement of theorem_statements.txt
(CORRESPONDENCE_STATEMENTS; the mutated block is written as one whitespace-normalised line) or, for d2_south, the
source of CarrierCode.lean (CORRESPONDENCE_CARRIER_SOURCE) - runs the checker against that copy with every other
input read from the root, and requires exit status 1 with the targeted FAIL lines; the sha256 of the root's evidence
files and of the four module sources is compared before and after (unchanged). Usage:
  python3 -I statement_correspondence_negative_control.py <case> <checker.py> <scratch copy path> <output file>
with CORRESPONDENCE_ROOT naming the root (default: the repository). Cases: d2_south (two headings), s15_endpoint
(both endpoint states), s15_pose (no closed pose), s21_odd (no oddness), s27_nested (corners deleted once),
s16_oldbound (not the older projection bound)."""
import os, re, sys, subprocess, hashlib
from pathlib import Path
case, checker, copy_path, out_path = sys.argv[1:5]
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
ev = root/'docs/m6_confined_duration_evidence'
MODS = ['CarrierCode', 'ConfinedDuration', 'EqualVisitedDuration', 'CornerExcludedDuration']
carrier = root/'TurmiteLean/Parity/CarrierCode.lean'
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
V = 'TurmiteLean\\.Parity\\.visitedIter i TurmiteLean\\.Parity\\.blank TurmiteLean\\.Parity\\.emptyVisited'
CASES = {
  'd2_south': ('SOURCE', 'arrivalHeadingBit', r'\| Side\.south => 1', '| Side.south => 0',
               "[D2]'s source with `Side.south => 1` replaced by `Side.south => 0` (two headings)",
               ['FAIL  (a) [D2] arrivalHeadingBit', 'FAIL  (d) the source of [D2] maps']),
  's15_endpoint': ('PRINTED', 'confined_interval_states_le', r'b - a \+ 1 ≤', 'b - a ≤',
                   'printed [S15] with `b - a + 1 ≤` replaced by `b - a ≤` (both endpoint states)',
                   ['FAIL  (a) [S15] confined_interval_states_le', 'FAIL  (e) printed [S15] carries']),
  's15_pose': ('PRINTED', 'confined_interval_states_le', r'a ≤ b → L\.Nodup → ',
               'a ≤ b → (TurmiteLean.Parity.W σ₀ a).cell = (TurmiteLean.Parity.W σ₀ b).cell → L.Nodup → ',
               'printed [S15] with an inserted `(W σ₀ a).cell = (W σ₀ b).cell →` (no closed pose)',
               ['FAIL  (a) [S15] confined_interval_states_le', 'FAIL  (b) printed [S15] and [S16] have exactly the hypotheses',
                'FAIL  (b) no hypothesis of printed']),
  's21_odd': ('PRINTED', 'equal_visited_returns_duration_lt', r'i < j → ', 'i < j → i % 2 = 1 → ',
              'printed [S21] with an inserted `i % 2 = 1 →` (no oddness)',
              ['FAIL  (a) [S21] equal_visited_returns_duration_lt', 'FAIL  (h) no new printed statement contains `% 2`',
               'FAIL  (h) printed [S21] has exactly the hypotheses',
               'FAIL  (h) no new printed statement other than the finite tables']),
  's27_nested': ('PRINTED', 'corner_excluded_duration_lt',
                 r'TurmiteLean\.Parity\.CornerExcludedCarrier \(' + V + r'\) x',
                 'TurmiteLean.Parity.CornerExcludedCarrier (TurmiteLean.Parity.CornerExcludedCarrier '
                 '(TurmiteLean.Parity.visitedIter i TurmiteLean.Parity.blank TurmiteLean.Parity.emptyVisited)) x',
                 'printed [S27] with the carrier nested in itself (corners deleted once)',
                 ['FAIL  (a) [S27] corner_excluded_duration_lt', 'FAIL  (g) in the printed statements CornerExcludedCarrier is applied',
                  'FAIL  (g) no printed statement nests', 'FAIL  (h) printed [S27] has exactly the hypotheses']),
  's16_oldbound': ('PRINTED', 'confined_interval_duration_lt', r'2 \* L\.length \* 4 \^ L\.length',
                   'L.length * 2 ^ (7 * L.length + 2)',
                   'printed [S16] with `2 * L.length * 4 ^ L.length` replaced by `L.length * 2 ^ (7 * L.length + 2)` (not the older projection bound)',
                   ['FAIL  (a) [S16] confined_interval_duration_lt', 'FAIL  (d) every printed state-count or duration bound',
                    'FAIL  (e) printed [S16] concludes']),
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
    new_blk, k = re.subn(pat, lambda _m: rep, norm(blk), count=1)
    assert k == 1 and new_blk != norm(blk), ('mutation did not apply', case)
    mutated = '\n'.join(lines[:start[0]] + [new_blk] + lines[end:])
    env['CORRESPONDENCE_STATEMENTS'] = copy_path
else:
    src = carrier.read_text(encoding='utf-8')
    mutated, k = re.subn(pat, lambda _m: rep, src, count=1)
    assert k == 1 and mutated != src, ('mutation did not apply', case)
    m0 = re.search(r'(?ms)^def arrivalHeadingBit.*?(?=\n\n)', src); m1 = re.search(r'(?ms)^def arrivalHeadingBit.*?(?=\n\n)', mutated)
    blk, new_blk = m0.group(0), m1.group(0)
    env['CORRESPONDENCE_CARRIER_SOURCE'] = copy_path
before = tree_hash()
Path(copy_path).write_text(mutated, encoding='utf-8')
r = subprocess.run([sys.executable, '-I', checker], env=env, capture_output=True, text=True)
after = tree_hash()
hit = [e for e in expected if any(l.startswith(e) for l in r.stdout.splitlines())]
good = r.returncode == 1 and hit == expected and before == after
head = [f'negative control {case}: {what}',
        f'mutated {"block of " + name if kind == "PRINTED" else "definition " + name + " in a copy of CarrierCode.lean"} (scratch copy {Path(copy_path).name}):',
        blk, '--- became ---', new_blk,
        f'checker exit status: {r.returncode} (expected 1)',
        f'targeted FAIL lines found: {hit} (expected {expected})',
        f'evidence files and module sources of the root unchanged (sha256 of the listing before/after): {before == after} ({after[:16]})',
        f'VERDICT: {"PASS (the checker rejects the mutation)" if good else "FAIL"}', '--- checker output ---']
Path(out_path).write_text('\n'.join(head) + '\n' + r.stdout + r.stderr, encoding='utf-8')
print('\n'.join(head[-5:]))
sys.exit(0 if good else 1)
