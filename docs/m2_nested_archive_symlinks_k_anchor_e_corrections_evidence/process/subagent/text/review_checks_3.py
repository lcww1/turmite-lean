"""review_checks_3.py -- Phase P3, Step 2: the quotations of A/text/review_of_session_texts.txt.

Every quotation of the reading is written "quoted text" [file:line] or [file:first-last], with file one of IN3/...,
IN2/..., OPEN/... or A/... (IN3 = SP/nsc_inputs_p3, IN2 = SP/nsc_inputs_p2, OPEN = SP/nsc_inputs_open, A = SP/nsc).
The script pairs the double quotes of the reading in order, and for each quotation followed by a tag checks that the
quoted text, with all whitespace collapsed, occurs in the cited lines joined by spaces (whitespace collapsed too).
Quotations without a tag are listed for review. It also counts the findings T-n by kind, the items N-n and C-x, and
gives the sha256 and line counts of the two texts read.
Opens no path under the repository and no Lean file. Starts no process. Prints and writes (exclusive create)
A/text/review_checks_3_<label>.txt.
Usage: python3 -I review_checks_3.py <label>"""
import hashlib
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
ROOTS = {'IN3': SP + '/nsc_inputs_p3', 'IN2': SP + '/nsc_inputs_p2', 'OPEN': SP + '/nsc_inputs_open', 'A': A}
READING = A + '/text/review_of_session_texts.txt'
label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label), label
out = []


def say(s=''):
    out.append(s)
    print(s, flush=True)


def norm(s):
    return ' '.join(s.split())


raw = open(READING, encoding='utf-8').read()
text = norm(raw)
say(f'review_checks_3.py {label}: A/text/review_of_session_texts.txt, {len(raw.splitlines())} lines, '
    f'sha256 {hashlib.sha256(raw.encode("utf-8")).hexdigest()}')
for rel in ['IN3/evidence_README_v2.md', 'IN3/commit_message_v2.txt']:
    p = ROOTS['IN3'] + rel[3:]
    b = open(p, 'rb').read()
    say(f'  read: {rel}: {len(b.decode("utf-8").splitlines())} lines, sha256 {hashlib.sha256(b).hexdigest()}')

pos = [m.start() for m in re.finditer('"', text)]
say(f'double quotes in the reading: {len(pos)} ({"even" if len(pos) % 2 == 0 else "ODD: pairing unreliable"})')
TAG = re.compile(r' \[((?:IN3|IN2|OPEN|A)/[A-Za-z0-9_./-]+):([0-9]+)(?:-([0-9]+))?\]')
cache = {}
ok, bad, untagged = [], [], []
for k in range(0, len(pos) - 1, 2):
    q = text[pos[k] + 1:pos[k + 1]]
    m = TAG.match(text, pos[k + 1] + 1)
    if not m:
        untagged.append(q)
        continue
    rel, a = m.group(1), int(m.group(2))
    b = int(m.group(3)) if m.group(3) else a
    root, rest = rel.split('/', 1)
    path = ROOTS[root] + '/' + rest
    if '/docs/' in path or path.endswith('.lean') or not path.startswith(SP + '/'):
        bad.append(f'REFUSED path: {rel}')
        continue
    if path not in cache:
        cache[path] = open(path, encoding='utf-8').read().split('\n')
    lines = cache[path]
    if not (1 <= a <= b <= len(lines)):
        bad.append(f'line range outside the file: {rel}:{a}-{b} ({len(lines)} lines)')
        continue
    span = norm(' '.join(lines[a - 1:b]))
    entry = f'{rel}:{a}' + (f'-{b}' if b != a else '') + f' "{q[:70]}{"..." if len(q) > 70 else ""}"'
    (ok if norm(q) in span else bad).append(entry)
say(f'tagged quotations: {len(ok) + len(bad)}; found on the cited lines: {len(ok)}; not found or refused: {len(bad)}')
for x in bad:
    say('  NOT FOUND: ' + x)
files = sorted(set(e.split(':')[0] for e in ok))
say(f'files cited: {len(files)}: ' + ', '.join(files))
say(f'quotations without a tag (for review): {len(untagged)}')
for q in untagged:
    say(f'  "{q[:100]}"')

kinds = re.findall(r'^T-([0-9]+) (FACT|WORDING)', raw, flags=re.M)
nums = [int(n) for n, _ in kinds]
say(f'findings: {len(kinds)} (numbered 1..{max(nums) if nums else 0}, contiguous: {nums == list(range(1, len(nums) + 1))}); '
    f'FACT {sum(1 for _, k in kinds if k == "FACT")}, WORDING {sum(1 for _, k in kinds if k == "WORDING")}')
say('  FACT: ' + ', '.join('T-' + n for n, k in kinds if k == 'FACT'))
nitems = [int(n) for n in re.findall(r'^ +N-([0-9]+) ', raw, flags=re.M)]
say(f'not checkable now: {len(nitems)} (contiguous: {nitems == list(range(1, len(nitems) + 1))})')
citems = re.findall(r'^ +C-([a-z]) ', raw, flags=re.M)
say(f'coverage items: {len(citems)} ({", ".join("C-" + c for c in citems)})')
say(f'RESULT: {"ALL QUOTATIONS FOUND" if not bad and len(pos) % 2 == 0 else "PROBLEMS"}')
with open(f'{A}/text/review_checks_3_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
