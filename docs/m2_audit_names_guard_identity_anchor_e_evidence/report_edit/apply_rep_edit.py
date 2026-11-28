"""apply_rep_edit.py -- Phase 3 step 2: applies the four OLD -> NEW pairs of the session's final text (second version,
IN3/final_B5_B7_v2.md) to a COPY of docs/m2_verifier_repair_terminal_contact_report.md, writing A/rep_after_edit.md;
checks: each OLD occurs exactly once (in the report as it stands, and once more at its turn while the pairs are
applied in order), no pair overlaps another; the result has the expected sha256 and 171 lines and differs from the
report in exactly its lines 129, 137 and 139; writes the unified diff of the report against the result. Reads only
the report and the pairs; writes only the two outputs (mode 'x'). Frozen once run.
Usage: python3 -I apply_rep_edit.py REPORT PAIRS OUT_MD OUT_DIFF EXPECTED_SHA256
"""
import difflib, hashlib, os, sys

REP, PAIRS, OUT, DIFF, EXPECTED = sys.argv[1:6]
assert not os.path.lexists(OUT) and not os.path.lexists(DIFF), 'an output exists already'
src = open(REP, encoding='utf-8').read()
plines = open(PAIRS, encoding='utf-8').read().split('\n')
olds = [plines[i + 1] for i, l in enumerate(plines) if l == 'OLD:']
news = [plines[i + 1] for i, l in enumerate(plines) if l == 'NEW:']
assert len(olds) == 4 and len(news) == 4, (len(olds), len(news))
print(f'report {REP}: {len(src.splitlines())} lines, {len(src.encode())} bytes, sha256 {hashlib.sha256(src.encode()).hexdigest()}')
print(f'pairs {PAIRS}: {len(olds)} OLD -> NEW pairs (each block one line)')
rep_lines = src.split('\n')
for k, old in enumerate(olds, 1):
    n = src.count(old)
    where = [i + 1 for i, l in enumerate(rep_lines) if old in l]
    print(f'pair {k}: OLD occurs {n} time(s) in the report, on line(s) {where}; OLD {len(old)} characters -> NEW {len(news[k - 1])}')
    assert n == 1, f'pair {k}: OLD occurs {n} times'
for a in range(4):
    for b in range(4):
        if a != b:
            assert olds[a] not in olds[b] and olds[a] not in news[b], f'pairs {a + 1} and {b + 1} overlap'
text = src
for k, (old, new) in enumerate(zip(olds, news), 1):
    assert text.count(old) == 1, f'pair {k}: OLD occurs {text.count(old)} times at its turn'
    text = text.replace(old, new, 1)
with open(OUT, 'x', encoding='utf-8') as f:
    f.write(text)
sha = hashlib.sha256(text.encode()).hexdigest()
a, b = src.split('\n'), text.split('\n')
changed = [i + 1 for i in range(min(len(a), len(b))) if a[i] != b[i]]
print(f'result {OUT}: {len(text.splitlines())} lines, {len(text.encode())} bytes, sha256 {sha}')
print(f'  sha256 as expected ({EXPECTED}): {sha == EXPECTED}')
print(f'  171 lines: {len(text.splitlines()) == 171}; same line count as the report: {len(a) == len(b)}')
print(f'  lines that differ from the report: {changed}; exactly 129, 137 and 139: {changed == [129, 137, 139]}')
d = list(difflib.unified_diff(src.splitlines(keepends=True), text.splitlines(keepends=True),
                              'a/docs/m2_verifier_repair_terminal_contact_report.md (before)',
                              'b/docs/m2_verifier_repair_terminal_contact_report.md (after)'))
with open(DIFF, 'x', encoding='utf-8') as f:
    f.writelines(d)
print(f'unified diff {DIFF}: {sum(1 for l in d if l.startswith("+") and not l.startswith("+++"))} lines added, '
      f'{sum(1 for l in d if l.startswith("-") and not l.startswith("---"))} removed, {sum(1 for l in d if l.startswith("@@"))} hunks')
ok = sha == EXPECTED and len(text.splitlines()) == 171 and changed == [129, 137, 139]
print('RESULT: ' + ('ALL CHECKS OK' if ok else 'A CHECK FAILED'))
sys.exit(0 if ok else 1)
