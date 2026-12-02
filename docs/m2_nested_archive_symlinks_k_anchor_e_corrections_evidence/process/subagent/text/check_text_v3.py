"""check_text_v3.py -- checks A/text/main_text_v3.md (the third version of the report, Phase P4). A copy of
check_text_v2.py with these changes only: the text is v3; the limits are those of the P4 brief; the staged tree is
A/stage_p4/place by default (a second argument names another place root, e.g. A/stage_final/place for a draft check);
and a new check: the Summary and Part B must be byte-identical to v2's (P4 brief, Step 1). Unchanged from v2:
evidence paths that the P3 brief lists as the session's (the P4 brief adds E/process/session/** in general, which the
list's folder entry covers) are reported as the session's and must NOT be in this tree; and Part B must end with the
corrected verdict (no heading after "### The corrected verdict" inside Part B).
- Words (whitespace-separated tokens) in all and per part -- the title and branch line, Summary, Part A, Part B,
  Part C -- against the limits of the P4 brief.
- Every citation tag: a backticked quotation directly followed by [M2:<repository-relative path>:<line>] (or
  <line>-<line>), [C:<line>] or [E:<path in the evidence folder>:<line>], found verbatim on that line (a span: in its
  lines joined by a single space, after stripping each line). M2 and C as in A/paper/check_note_v1.py: an M2 path must
  be the report to correct or a file of the permitted list SP/nsc_inputs_paper/lean_files_no_replay.txt, and the six
  closed modules are refused before any file is opened; a C line is a line of OPEN/commission_nsc.txt. An E path is
  read in the staged tree <place root>/<evidence folder>; before that tree exists an E tag is reported as not checked.
  An E tag on a path of the session is a problem (it cannot be checked here).
- Every line of a fenced block must equal a whole line of A/commands_run.txt (the command lines as recorded),
  compared with trailing whitespace removed on both sides (the recorded control lines end in one space).
- Backticked strings without a tag (none expected; fenced blocks and tagged quotations removed first).
- Double-quoted strings outside tags and fences are listed for review (not counted as problems).
- Once the staged tree exists, every evidence path the text names (E/...) must exist in it, unless it is a path of
  the session, which must not exist in it.
- The Summary and Part B (each from its "## " heading to the next "## " heading) equal v2's byte for byte.
Reads files by name only; starts no process; writes (exclusive create) A/text/check_text_v3_<label>.txt.
Usage: python3 -I check_text_v3.py <label> [<place root>]"""
import collections
import os
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
TEXT = A + '/text/main_text_v3.md'
TEXT_V2 = A + '/text/main_text_v2.md'
LIST = SP + '/nsc_inputs_paper/lean_files_no_replay.txt'
COMMISSION = SP + '/nsc_inputs_open/commission_nsc.txt'
COMMANDS = A + '/commands_run.txt'
REPORT = 'docs/m2_focused_archive_guard_component_k_anchor_e_report.md'
EVIDENCE = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
PLACE = sys.argv[2] if len(sys.argv) > 2 else A + '/stage_p4/place'
assert PLACE.startswith(A + '/') and '..' not in PLACE.split('/'), PLACE
STAGE = PLACE + '/' + EVIDENCE
CLOSED = {'BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean'}
LIMITS = [('all', 6450), ('Summary', 220), ('Part A', 1860), ('Part B', 2950), ('Part C', 1650)]
# The paths of the session's staged tree (P3 brief, Step 2; P4 brief, Step 2): exact files, and folders (a trailing
# slash) whose whole content is the session's.
SESSION_FILES = {'README.md', 'MANIFEST.sha256', 'focused_run/session_cmp_of_five_outputs.txt',
                 'focused_run/session_cmp_of_five_outputs_first_wrong_signature_count.txt',
                 'paper/session_note_closed.md', 'paper/cite_check_nsc.py', 'paper/cite_check_nsc_v2.py',
                 'paper/session_cite_check_of_final_text.txt'}
SESSION_DIRS = ('process/session/', 'guard/session_sample/')


def is_session(rel):
    r = rel.rstrip('/')
    return r in SESSION_FILES or any(r + '/' == d or r.startswith(d) for d in SESSION_DIRS)


label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label)
staged = os.path.isdir(STAGE)
text = open(TEXT, encoding='utf-8').read()
lines = text.split('\n')
out = [f'check_text_v3.py {label}: {TEXT.replace(SP + "/", "SP/")}',
       f'place root: {PLACE.replace(SP + "/", "SP/")}',
       f'lines: {len(lines) - (1 if text.endswith(chr(10)) else 0)}; staged tree present: {staged}']

# words per part
words = collections.Counter()
part = 'title and branch line'
part_headings = collections.defaultdict(list)
for ln in lines:
    m = re.match(r'## (Summary|Part A|Part B|Part C)\b', ln)
    if m:
        part = m.group(1)
    words[part] += len(ln.split())
    if ln.startswith('### '):
        part_headings[part].append(ln)
words['all'] = len(text.split())
over = []
out.append('words (whitespace-separated tokens):')
out.append(f'  title and branch line: {words["title and branch line"]}')
for name, limit in LIMITS:
    ok = words[name] <= limit
    if not ok:
        over.append(name)
    out.append(f'  {name}: {words[name]} (limit {limit}) {"ok" if ok else "OVER"}')

# Part B ends with the corrected verdict
b_heads = part_headings['Part B']
verdict_last = bool(b_heads) and b_heads[-1] == '### The corrected verdict'
out.append(f'Part B subsections: {len(b_heads)}; the last: {b_heads[-1] if b_heads else None!r}; '
           f'Part B ends with the corrected verdict: {verdict_last}')

# the Summary and Part B against v2's, byte for byte (each from its "## " heading to the next "## " heading)
v2_text = open(TEXT_V2, encoding='utf-8').read()


def part_text(t, name):
    m = re.search(r'^## ' + name + r'\b.*?(?=^## |\Z)', t, re.S | re.M)
    return m.group(0) if m else None


same = {}
for name in ('Summary', 'Part B'):
    x, y = part_text(v2_text, name), part_text(text, name)
    same[name] = x is not None and y is not None and x.encode('utf-8') == y.encode('utf-8')
    out.append(f'{name} byte-identical to v2\'s: {same[name]} (v2: {len(x.encode("utf-8")) if x else None} bytes, '
               f'v3: {len(y.encode("utf-8")) if y else None} bytes)')
not_same = [n for n, s in same.items() if not s]

# fenced blocks: every line a whole line of commands_run.txt (trailing whitespace removed on both sides)
recorded_raw = open(COMMANDS, encoding='utf-8').read().split('\n')
recorded = set(r.rstrip() for r in recorded_raw)
fenced, rest, inside = [], [], False
for ln in lines:
    if ln.strip().startswith('```'):
        inside = not inside
        continue
    (fenced if inside else rest).append(ln)
fenced_bad = [f for f in fenced if f.rstrip() not in recorded]
out.append(f'fenced lines: {len(fenced)}; equal to a whole line of A/commands_run.txt (trailing whitespace removed; '
           f'{sum(1 for r in recorded_raw if r != r.rstrip())} recorded lines end in whitespace): '
           f'{len(fenced) - len(fenced_bad)}; not equal: {len(fenced_bad)}' + (' (an unclosed fence)' if inside else ''))
out += ['  NOT RECORDED: ' + repr(f[:100]) for f in fenced_bad]
body = '\n'.join(rest)

# tags
permitted = set(l.strip() for l in open(LIST, encoding='utf-8') if l.strip())
tag_re = re.compile(r'`([^`]+)`\[(M2|C|E):([^\]]+)\]')
cache = {}


def lines_of(path):
    if path not in cache:
        cache[path] = open(path, encoding='utf-8').read().split('\n')
    return cache[path]


kinds, bad, unchecked = collections.Counter(), [], []
for m in tag_re.finditer(body):
    quote, kind, ref = m.group(1), m.group(2), m.group(3)
    if kind == 'C':
        lm = re.fullmatch(r'([0-9]+)(?:-([0-9]+))?', ref)
        path, label_kind = COMMISSION, 'C'
    else:
        p, _, ln = ref.rpartition(':')
        lm = re.fullmatch(r'([0-9]+)(?:-([0-9]+))?', ln)
        if kind == 'E':
            if '..' in p.split('/') or p.startswith('/'):
                bad.append(f'E path not inside the evidence folder: {ref}')
                continue
            if is_session(p):
                bad.append(f'E tag on a path of the session (not checkable here): {ref}')
                continue
            if not staged:
                unchecked.append(ref)
                continue
            path, label_kind = STAGE + '/' + p, 'E staged'
            if not os.path.isfile(path):
                bad.append(f'E file not in the staged tree: {ref}')
                continue
        elif p.split('/')[-1] in CLOSED:
            bad.append(f'CLOSED MODULE CITED, not opened: {ref}')
            continue
        elif p == REPORT:
            path, label_kind = REPO + '/' + p, 'M2 report'
        elif p in permitted:
            path, label_kind = REPO + '/' + p, 'M2 Lean'
        else:
            bad.append(f'path neither the report nor in the permitted list, not opened: {ref}')
            continue
    if not lm:
        bad.append(f'malformed line in {kind}:{ref}')
        continue
    a = int(lm.group(1))
    b = int(lm.group(2) or a)
    ls = lines_of(path)
    if not (1 <= a <= b <= len(ls)):
        bad.append(f'line out of range: {kind}:{ref}')
        continue
    span = ' '.join(l.strip() for l in ls[a - 1:b])
    if quote not in (ls[a - 1] if a == b else span):
        bad.append(f'NOT FOUND on {kind}:{ref}: {quote!r}')
        continue
    kinds[label_kind] += 1
stripped = tag_re.sub('', body)
untagged = list(re.finditer(r'`([^`]*)`', stripped))
dquoted = re.findall(r'"[^"\n]*"|“[^”\n]*”', stripped)
out.append(f'tags checked and found: {sum(kinds.values())} ({", ".join(f"{k} {n}" for k, n in sorted(kinds.items()))})')
out.append(f'tags not found or refused: {len(bad)}')
out += ['  ' + x for x in bad]
out.append(f'tags not checked (E tags before staging): {len(unchecked)}')
out += ['  ' + x for x in unchecked]
out.append(f'backticked strings without a tag: {len(untagged)}')
out += ['  ' + repr(u.group(0)[:80]) for u in untagged]
out.append(f'double-quoted strings outside tags and fences (for review): {len(dquoted)}')
out += ['  ' + repr(d[:80]) for d in dquoted]
out.append(f'distinct files opened for the tags: {len(cache)}')
out += ['  ' + p.replace(STAGE + '/', 'E/').replace(REPO + '/', '').replace(SP + '/', 'SP/') for p in sorted(cache)]

# evidence paths named by the text
refs = sorted(set(r.rstrip('.,;:)') for r in re.findall(r'\bE/[A-Za-z0-9_./-]*', body)))
mine = [r for r in refs if not is_session(r[2:])]
theirs = [r for r in refs if is_session(r[2:])]
missing, wrongly_present = [], []
if staged:
    for r in mine:
        if not os.path.exists(os.path.join(STAGE, r[2:].rstrip('/'))):
            missing.append(r)
    for r in theirs:
        if os.path.exists(os.path.join(STAGE, r[2:].rstrip('/'))):
            wrongly_present.append(r)
    out.append(f'evidence paths named (E/...): {len(refs)}; of this tree: {len(mine)}, present: '
               f'{len(mine) - len(missing)}, missing: {len(missing)}; of the session (P3 brief list): {len(theirs)}, '
               f'wrongly present in this tree: {len(wrongly_present)}')
    out += ['  MISSING: ' + r for r in missing]
    out += ['  the session\'s path, not in this tree (placed by the session): ' + r for r in theirs]
    out += ['  WRONGLY PRESENT (a path of the session): ' + r for r in wrongly_present]
else:
    out.append(f'evidence paths named (E/...): {len(refs)}; not checked (no staged tree yet); of the session: '
               f'{len(theirs)}')
problems = (over or fenced_bad or inside or bad or unchecked or untagged or missing or wrongly_present or not staged
            or not verdict_last or not_same)
out.append('RESULT: ' + ('ALL CHECKS PASSED' if not problems else 'PROBLEMS' if (over or fenced_bad or inside or bad
                                                                                  or untagged or missing
                                                                                  or wrongly_present
                                                                                  or not verdict_last
                                                                                  or not_same)
                         else 'NO PROBLEM FOUND SO FAR; E tags and E paths wait for the staged tree'))
with open(f'{A}/text/check_text_v3_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
