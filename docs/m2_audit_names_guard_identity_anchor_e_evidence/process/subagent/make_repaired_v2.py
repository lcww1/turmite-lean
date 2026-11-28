"""make_repaired_v2.py -- Phase 2 step 1: make A/verify_parity_repaired_v2.sh from A/verify_parity_repaired_v1.sh by ONE
exact replacement, the tname line (line 439): every literal guillemet of the name pattern becomes its six-character
escape (U+00AB -> backslash u00ab, U+00BB -> backslash u00bb, lower-case hex as intended in Phase 1), which `re`
itself interprets inside the raw string, so that both Python here-documents are ASCII-only again. The new line is
BUILT here from the old one by that mapping, the backslash as chr(92), and not typed: the Write tool stores a typed
backslash-u escape as the character itself (Phase 1, failures.txt; the brief's own line 15 holds the literal
characters for the same reason, which this script prints in ascii() form and maps the same way for comparison).
Then: the diffs (v1 -> v2 and baseline -> v2 into OUT_DIFF; baseline -> v2 alone into OUT_DIFF_BASELINE), the ASCII
check of both here-documents, `sh -n`, compile() of both here-documents, and a behavioural check that the old and
the new pattern accept and reject the same names. Frozen once run.

Usage: python3 -I make_repaired_v2.py BASELINE_SH V1_SH OUT_V2 OUT_DIFF OUT_DIFF_BASELINE BRIEF REFERENCE_AUDIT
"""
import difflib, hashlib, os, re, subprocess, sys

BASE, V1, OUT, DIFF, DIFFB, BRIEF, REF = sys.argv[1:8]
assert not any(os.path.lexists(p) for p in (OUT, DIFF, DIFFB)), 'an output exists already'
BS, LQ, RQ = chr(92), chr(0xab), chr(0xbb)
base = open(BASE, encoding='utf-8').read()
v1 = open(V1, encoding='utf-8').read()
lines = v1.split('\n')
old = [l for l in lines if l.startswith('tname = re.compile(')]
assert len(old) == 1, old
OLD = old[0]
print(f'v1: the tname line is line {lines.index(OLD) + 1}: {ascii(OLD)}')
assert lines.index(OLD) + 1 == 439
NEW = OLD.replace(LQ, BS + 'u00ab').replace(RQ, BS + 'u00bb')
expected = 'tname = re.compile(r"(?:' + BS + 'u00ab[^' + BS + 'u00bb]*' + BS + 'u00bb|[^' + BS + 's' + BS + 'u00ab])+")'
assert NEW == expected and NEW.isascii() and NEW != OLD
print(f'new tname line, ascii(): {ascii(NEW)}  ({len(NEW)} characters, ASCII only: {NEW.isascii()})')
brief_line = open(BRIEF, encoding='utf-8').read().split('\n')[14]
m = re.search('`(tname = [^`]*)`', brief_line)
brief_text = m.group(1)
print(f'the brief, line 15, between the backticks, ascii(): {ascii(brief_text)}')
print(f'  literal guillemets in it: {brief_text.count(LQ) + brief_text.count(RQ)}; backslash-u00 sequences in it: '
      f'{brief_text.count(BS + "u00")}; equal to the v1 line: {brief_text == OLD}')
mapped = brief_text.replace(LQ, BS + 'u00ab').replace(RQ, BS + 'u00bb')
print(f'  the brief text under the same mapping equals the new line: {mapped == NEW}')
assert mapped == NEW
assert v1.count(OLD + '\n') == 1
text = v1.replace(OLD + '\n', NEW + '\n', 1)
assert text.count(NEW + '\n') == 1 and OLD not in text
with open(OUT, 'x', encoding='utf-8') as f:
    f.write(text)
a1, a0, b = v1.splitlines(keepends=True), base.splitlines(keepends=True), text.splitlines(keepends=True)
d1 = list(difflib.unified_diff(a1, b, 'a/scripts/verify_parity.sh (repaired v1)', 'b/scripts/verify_parity.sh (repaired v2)'))
d0 = list(difflib.unified_diff(a0, b, 'a/scripts/verify_parity.sh (6a1e91bf)', 'b/scripts/verify_parity.sh (repaired v2)'))
with open(DIFF, 'x', encoding='utf-8') as f:
    f.write('# 1. v1 -> v2\n')
    f.writelines(d1)
    f.write('# 2. baseline (6a1e91bf) -> v2\n')
    f.writelines(d0)
with open(DIFFB, 'x', encoding='utf-8') as f:
    f.writelines(d0)
cnt = lambda d: (sum(1 for l in d if l.startswith('+') and not l.startswith('+++')),
                 sum(1 for l in d if l.startswith('-') and not l.startswith('---')),
                 sum(1 for l in d if l.startswith('@@')))
print(f'{OUT}: {len(b)} lines, sha256 {hashlib.sha256(text.encode()).hexdigest()}')
print(f'diff v1 -> v2: {cnt(d1)[0]} added, {cnt(d1)[1]} removed, {cnt(d1)[2]} hunk(s); '
      f'diff baseline -> v2: {cnt(d0)[0]} added, {cnt(d0)[1]} removed, {cnt(d0)[2]} hunks')
print(f'lines of v2 holding a byte outside ASCII: {[i for i, l in enumerate(b, 1) if not l.isascii()]} '
      f'(baseline: {[i for i, l in enumerate(a0, 1) if not l.isascii()]})')

tl = text.split('\n')
for opener in ('RESOLVED=$(python3 - "$ROOT" "$EVIDENCE" <<\'PY\'', 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\''):
    starts = [i for i, l in enumerate(tl) if l == opener]
    assert len(starts) == 1, opener
    end = tl.index('PY', starts[0] + 1)
    body = tl[starts[0] + 1:end]
    raw = ('\n'.join(body)).encode('utf-8')
    nonascii = [starts[0] + 2 + k for k, l in enumerate(body) if not l.isascii()]
    print(f'here-document {opener!r}: lines {starts[0] + 2}-{end}; bytes outside ASCII: '
          f'{sum(1 for c in raw if c > 127)}; lines holding one: {nonascii}')
    assert not nonascii
    compile('\n'.join(body) + '\n', opener, 'exec')
    print('  compiles')
r = subprocess.run(['sh', '-n', OUT], capture_output=True, text=True)
print(f'sh -n {OUT}: exit {r.returncode}; stderr {r.stderr!r}')
assert r.returncode == 0

# behaviour: the old pattern (literal characters) and the new one (escapes) decide alike
pat = lambda line: re.compile(re.search(r'r"(.*)"\)$', line).group(1))
p_old, p_new = pat(OLD), pat(NEW)
print(f'pattern text of the new line: {ascii(re.search(r"r\"(.*)\"\)$", NEW).group(1))}')
rec = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")
names = [rec.fullmatch(l).group(1) for l in open(REF, encoding='utf-8').read().splitlines()]
names += ['PaperReview.ordinaryName',
          '_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways.PlateauTerminalSliding.'
          + LQ + 'review anchor' + RQ]
bad = ['', 'a b', 'PaperReview.ordinary Name', 'x.review anchor', LQ + 'open space', LQ + 'a b' + RQ + ' c', 'a' + LQ + 'b']
cases = names + bad
same = all(bool(p_old.fullmatch(s)) == bool(p_new.fullmatch(s)) for s in cases)
acc = [s for s in cases if p_new.fullmatch(s)]
print(f'behavioural check: {len(cases)} names ({len(names)} printed by Lean, {len(bad)} malformed); old and new pattern '
      f'decide alike: {same}; accepted by the new: {len(acc)} (all {len(names)} printed names: '
      f'{all(p_new.fullmatch(s) for s in names)}; malformed accepted: {[s for s in bad if p_new.fullmatch(s)]})')
assert same and all(p_new.fullmatch(s) for s in names) and not any(p_new.fullmatch(s) for s in bad)
