"""check_text_v1.py -- checks A/text/main_text_v1.md (the first version of the report, Phase P2).
- Words (whitespace-separated tokens) in all and per part -- the title and branch line, Summary, Part A, Part B,
  Part C -- against the limits of the P2 brief.
- Every citation tag: a backticked quotation directly followed by [M2:<repository-relative path>:<line>] (or
  <line>-<line>), [C:<line>] or [E:<path in the evidence folder>:<line>], found verbatim on that line (a span: in its
  lines joined by a single space, after stripping each line). M2 and C as in A/paper/check_note_v1.py: an M2 path must
  be the report to correct or a file of the permitted list SP/nsc_inputs_paper/lean_files_no_replay.txt, and the six
  closed modules are refused before any file is opened; a C line is a line of OPEN/commission_nsc.txt. An E path is
  read in the staged tree A/stage/place/<evidence folder>; before that tree exists an E tag is reported as not checked.
- Every line of a fenced block must equal a whole line of A/commands_run.txt (the command lines as recorded),
  compared with trailing whitespace removed on both sides (the recorded control lines end in one space).
- Backticked strings without a tag (none expected; fenced blocks and tagged quotations removed first).
- Double-quoted strings outside tags and fences are listed for review (not counted as problems).
- Once the staged tree exists, every evidence path the text names (E/...) must exist in it.
Reads files by name only; starts no process; writes (exclusive create) A/text/check_text_v1_<label>.txt.
Usage: python3 -I check_text_v1.py <label>"""
import collections
import os
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
TEXT = A + '/text/main_text_v1.md'
LIST = SP + '/nsc_inputs_paper/lean_files_no_replay.txt'
COMMISSION = SP + '/nsc_inputs_open/commission_nsc.txt'
COMMANDS = A + '/commands_run.txt'
REPORT = 'docs/m2_focused_archive_guard_component_k_anchor_e_report.md'
EVIDENCE = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
STAGE = A + '/stage/place/' + EVIDENCE
CLOSED = {'BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean'}
LIMITS = [('all', 5900), ('Summary', 220), ('Part A', 1800), ('Part B', 2900), ('Part C', 850)]

label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label)
staged = os.path.isdir(STAGE)
text = open(TEXT, encoding='utf-8').read()
lines = text.split('\n')
out = [f'check_text_v1.py {label}: {TEXT.replace(SP + "/", "SP/")}',
       f'lines: {len(lines) - (1 if text.endswith(chr(10)) else 0)}; staged tree present: {staged}']

# words per part
words = collections.Counter()
part = 'title and branch line'
for ln in lines:
    m = re.match(r'## (Summary|Part A|Part B|Part C)\b', ln)
    if m:
        part = m.group(1)
    words[part] += len(ln.split())
words['all'] = len(text.split())
over = []
out.append('words (whitespace-separated tokens):')
out.append(f'  title and branch line: {words["title and branch line"]}')
for name, limit in LIMITS:
    ok = words[name] <= limit
    if not ok:
        over.append(name)
    out.append(f'  {name}: {words[name]} (limit {limit}) {"ok" if ok else "OVER"}')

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
missing = []
if staged:
    for r in refs:
        rel = r[2:].rstrip('/')
        if not os.path.exists(os.path.join(STAGE, rel)):
            missing.append(r)
    out.append(f'evidence paths named (E/...): {len(refs)}; present in the staged tree: {len(refs) - len(missing)}; '
               f'missing: {len(missing)}')
    out += ['  MISSING: ' + r for r in missing]
else:
    out.append(f'evidence paths named (E/...): {len(refs)}; not checked (no staged tree yet)')
problems = over or fenced_bad or inside or bad or unchecked or untagged or missing or not staged
out.append('RESULT: ' + ('ALL CHECKS PASSED' if not problems else 'PROBLEMS' if (over or fenced_bad or inside or bad
                                                                                  or untagged or missing)
                         else 'NO PROBLEM FOUND SO FAR; E tags and E paths wait for the staged tree'))
with open(f'{A}/text/check_text_v1_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
