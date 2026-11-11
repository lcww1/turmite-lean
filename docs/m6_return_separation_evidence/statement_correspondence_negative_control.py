"""Negative controls of statement_correspondence_check.py (m6-return-separation). Each case mutates ONE printed statement
in a scratch COPY of theorem_statements.txt, runs the checker against that copy (CORRESPONDENCE_STATEMENTS) with every
other input read from the root, and requires exit status 1 with the targeted FAIL line; the sha256 of the root's
evidence files is compared before and after (unchanged). Usage:
  python3 -I statement_correspondence_negative_control.py <case> <checker.py> <scratch copy path> <output file>
with CORRESPONDENCE_ROOT naming the root (default: the repository). Cases: a0_blockaligned, rec_oddness, visits_range,
a1_count2, a1_noparity."""
import os, re, sys, subprocess, hashlib
from pathlib import Path
case, checker, copy_path, out_path = sys.argv[1:5]
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
ev = root/'docs/m6_return_separation_evidence'
def tree_hash():
    h = hashlib.sha256()
    for p in sorted(ev.iterdir()):
        h.update(p.name.encode() + b' ' + hashlib.sha256(p.read_bytes()).hexdigest().encode() + b'\n')
    return h.hexdigest()
CASES = {
  'a0_blockaligned': ('core_state_no_repeat', r'a < b →', 'TurmiteLean.Parity.BlockAligned σ₀ → a < b →',
                      'printed A0 with an inserted `BlockAligned σ₀ →` (no extra hypothesis in A0)',
                      ['FAIL  (b) A0: exactly three antecedents', 'FAIL  (b) A0: none of']),
  'rec_oddness': ('returns_label_separation', r'i < j →', 'i % 2 = 1 → i < j →',
                  'printed REC with an inserted `i % 2 = 1 →` (no oddness in REC)',
                  ['FAIL  (b) REC: exactly two antecedents', 'FAIL  (b) REC: none of']),
  'visits_range': ('W_symbols_interval', r'\(List\.range n\)', '(List.range (n + 1))',
                   'printed VISITS with `List.range (n + 1)` (departures only)',
                   ['FAIL  (c) VISITS: the conclusion counts the departures', 'FAIL  (c) VISITS: neither']),
  'a1_count2': ('extremal_single_visit', r'\(List\.range \(b - a\)\) = 1', '(List.range (b - a)) = 2',
                'printed A1 with the count `= 2` (A1 exactly)',
                ['FAIL  (b) A1: the conclusion is ∃ c with exactly three conjuncts']),
  'a1_noparity': ('extremal_single_visit', r'TurmiteLean\.Parity\.parity \(\(TurmiteLean\.Parity\.W σ₀ a\)\.symbols c\) = 0 ∧\s*', '',
                  'printed A1 with the parity conjunct removed (A1 exactly)',
                  ['FAIL  (b) A1: the conclusion is ∃ c with exactly three conjuncts']),
}
name, pat, rep, what, expected = CASES[case]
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
before = tree_hash()
Path(copy_path).write_text(mutated, encoding='utf-8')
env = dict(os.environ); env['CORRESPONDENCE_STATEMENTS'] = copy_path; env.pop('CORRESPONDENCE_DRYRUN', None)
r = subprocess.run([sys.executable, '-I', checker], env=env, capture_output=True, text=True)
after = tree_hash()
hit = [e for e in expected if any(l.startswith(e) for l in r.stdout.splitlines())]
good = r.returncode == 1 and hit == expected and before == after
head = [f'negative control {case}: {what}',
        f'mutated block of {name} (scratch copy {copy_path}):', blk, '--- became ---', new_blk,
        f'checker exit status: {r.returncode} (expected 1)',
        f'targeted FAIL lines found: {hit} (expected {expected})',
        f'evidence files of the root unchanged (sha256 of the evidence-directory listing before/after): {before == after} ({after[:16]})',
        f'VERDICT: {"PASS (the checker rejects the mutation)" if good else "FAIL"}', '--- checker output ---']
Path(out_path).write_text('\n'.join(head) + '\n' + r.stdout + r.stderr, encoding='utf-8')
print('\n'.join(head[-4:]))
sys.exit(0 if good else 1)
