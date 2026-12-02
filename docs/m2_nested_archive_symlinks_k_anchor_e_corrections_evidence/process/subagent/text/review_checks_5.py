"""review_checks_5.py -- Phase P4, Step 2: the quotations of the second reading A/text/review_of_session_texts_v3.txt.
Every "quoted text" that is followed by a tag [ROOT/path:line] or [ROOT/path:first-last] (ROOT one of IN4, IN3, OPEN,
A; IN2 accepted) is looked up: the cited lines are joined with spaces; on both sides backticks are dropped and every
run of white space becomes one space; the quotation must occur in the joined lines. A path ending in .lean, or one
with a '..' component, is refused (none is cited). Also counted: the findings U-n by kind, the statuses of T-1 to
T-17 and C-a to C-e, the N-n items of section 4, and the double-quoted strings without a tag (listed, not checked).
Reads files by name under SP only; starts no process. Prints and writes (exclusive create)
A/text/review_checks_5_<label>.txt.
Usage: python3 -I review_checks_5.py <label>"""
import hashlib
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
ROOTS = {'IN4': SP + '/nsc_inputs_p4', 'IN3': SP + '/nsc_inputs_p3', 'IN2': SP + '/nsc_inputs_p2',
         'OPEN': SP + '/nsc_inputs_open', 'A': A}
READING = A + '/text/review_of_session_texts_v3.txt'
label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label), label
out = []


def say(s=''):
    out.append(s)
    print(s, flush=True)


def norm(s):
    return re.sub(r'\s+', ' ', s.replace('`', '')).strip()


raw = open(READING, 'rb').read()
text = raw.decode('utf-8')
say(f'review_checks_5.py {label}: SP/nsc/text/review_of_session_texts_v3.txt: {len(text.splitlines())} lines, '
    f'sha256 {hashlib.sha256(raw).hexdigest()}')
for rel in ['nsc_inputs_p4/evidence_README_v3.md', 'nsc_inputs_p4/commit_message_v3.txt', 'nsc/text/main_text_v3.md']:
    say(f'  read: SP/{rel}: sha256 {hashlib.sha256(open(SP + "/" + rel, "rb").read()).hexdigest()}')
ndq = text.count('"')
say(f'double-quote characters: {ndq} ({"even" if ndq % 2 == 0 else "odd: the pairing below is not reliable"})')
TAG = re.compile(r'\s*\[(IN4|IN3|IN2|OPEN|A)/([A-Za-z0-9_./-]+):([0-9]+)(?:-([0-9]+))?\]')
parts = text.split('"')
cache = {}
found = 0
problems = []
untagged = []
per_file = {}
for k in range(1, len(parts), 2):
    q = norm(parts[k])
    m = TAG.match(parts[k + 1]) if k + 1 < len(parts) else None
    if not m:
        untagged.append(q)
        continue
    root, rel = m.group(1), m.group(2)
    a = int(m.group(3))
    b = int(m.group(4)) if m.group(4) else a
    where = f'{root}/{rel}:{a}' + (f'-{b}' if b != a else '')
    if rel.endswith('.lean') or '..' in rel.split('/'):
        problems.append(f'REFUSED PATH [{where}]')
        continue
    p = ROOTS[root] + '/' + rel
    if p not in cache:
        try:
            cache[p] = open(p, encoding='utf-8').read().split('\n')
        except OSError as e:
            cache[p] = None
            problems.append(f'CANNOT READ [{where}]: {type(e).__name__}')
    lines = cache[p]
    if lines is None:
        continue
    if not (1 <= a <= b <= len(lines)):
        problems.append(f'LINE OUT OF RANGE [{where}] (the file has {len(lines)} lines)')
        continue
    seg = norm(' '.join(lines[a - 1:b]))
    if q in seg:
        found += 1
        per_file[f'{root}/{rel}'] = per_file.get(f'{root}/{rel}', 0) + 1
    else:
        problems.append(f'NOT ON THE LINE(S) [{where}]: "{q[:110]}"')
say(f'tagged quotations: {found + len(problems)}; found on the cited lines: {found}; problems: {len(problems)}')
for x in problems:
    say('  ' + x)
say('tagged quotations per file:')
for f in sorted(per_file):
    say(f'  {f}: {per_file[f]}')
say(f'double-quoted strings without a tag (listed, not checked): {len(untagged)}')
for u in untagged:
    say('  "' + u[:100] + '"')
U = re.findall(r'^(U-[0-9]+) (FACT|WORDING)', text, re.M)
T = re.findall(r'^(T-[0-9]+) (RESOLVED WITH A NEW PROBLEM|NOT RESOLVED|RESOLVED)', text, re.M)
C = re.findall(r'^(C-[a-e]) (RESOLVED WITH A NEW PROBLEM|NOT RESOLVED|RESOLVED)', text, re.M)
N = sorted(set(re.findall(r'^\s+(N-[0-9]+) ', text, re.M)), key=lambda x: int(x[2:]))
nf = sum(1 for _, k in U if k == 'FACT')
say(f'findings U-n: {len(U)} -- FACT {nf}, WORDING {len(U) - nf}: {", ".join(n for n, _ in U)}')
for name, items in (('T', T), ('C', C)):
    kinds = {}
    for _, k in items:
        kinds[k] = kinds.get(k, 0) + 1
    say(f'{name} items: {len(items)} -- ' + '; '.join(f'{k} {v}' for k, v in sorted(kinds.items())))
    say('  ' + ', '.join(f'{n} {k}' for n, k in items))
say(f'N items listed in section 4: {len(N)}: {", ".join(N)}')
ok = not problems and ndq % 2 == 0 and len(U) == 6 and len(T) == 17 and len(C) == 5 and len(N) == 18
say('RESULT: ' + ('ALL QUOTATIONS FOUND; counts as stated' if ok else 'PROBLEMS'))
with open(f'{A}/text/review_checks_5_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
