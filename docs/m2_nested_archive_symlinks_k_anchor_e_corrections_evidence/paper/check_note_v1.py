"""check_note_v1.py -- checks A/paper/correction_note_v1.md: its word count (whitespace-separated tokens), and every
citation tag. A tag is a backticked quotation followed directly by [M2:<repository-relative path>:<line>] (or
<line>-<line>) or [C:<line>]; the quotation must be found verbatim on that line (a span: in its lines joined by a single
space, after stripping each line). An M2 path must be the report to correct (docs/m2_focused_archive_guard_component_k_
anchor_e_report.md) or a file of the permitted list SP/nsc_inputs_paper/lean_files_no_replay.txt; the six closed
modules are refused before any file is opened. A [C:...] line is a line of OPEN/commission_nsc.txt. Also counted:
backticked strings with no tag (there should be none). Reads files by name only; starts no process; writes (exclusive
create) A/paper/check_note_v1_<label>.txt. Usage: python3 -I check_note_v1.py <label>"""
import collections
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
NOTE = A + '/paper/correction_note_v1.md'
LIST = SP + '/nsc_inputs_paper/lean_files_no_replay.txt'
COMMISSION = SP + '/nsc_inputs_open/commission_nsc.txt'
REPORT = 'docs/m2_focused_archive_guard_component_k_anchor_e_report.md'
CLOSED = {'BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean'}
label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label)
text = open(NOTE, encoding='utf-8').read()
permitted = set(l.strip() for l in open(LIST, encoding='utf-8') if l.strip())
out = [f'check_note_v1.py {label}: {NOTE}', f'words (whitespace-separated tokens): {len(text.split())} (limit 2600)']
tag_re = re.compile(r'`([^`]+)`\[(M2|C):([^\]]+)\]')
cache = {}


def lines_of(path):
    if path not in cache:
        cache[path] = open(path, encoding='utf-8').read().split('\n')
    return cache[path]


kinds, bad = collections.Counter(), []
for m in tag_re.finditer(text):
    quote, kind, ref = m.group(1), m.group(2), m.group(3)
    if kind == 'C':
        lm = re.fullmatch(r'([0-9]+)(?:-([0-9]+))?', ref)
        path, label_kind = COMMISSION, 'C'
    else:
        p, _, ln = ref.rpartition(':')
        lm = re.fullmatch(r'([0-9]+)(?:-([0-9]+))?', ln)
        if p.split('/')[-1] in CLOSED:
            bad.append(f'CLOSED MODULE CITED, not opened: {ref}')
            continue
        if p == REPORT:
            label_kind = 'M2 report'
        elif p in permitted:
            label_kind = 'M2 Lean'
        else:
            bad.append(f'path neither the report nor in the permitted list, not opened: {ref}')
            continue
        path = REPO + '/' + p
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
untagged = [s for s in re.finditer(r'`([^`]*)`', tag_re.sub('', text))]  # c2: tagged quotations removed first
out.append(f'tags checked and found: {sum(kinds.values())} ({", ".join(f"{k} {n}" for k, n in sorted(kinds.items()))})')
out.append(f'tags not found or refused: {len(bad)}')
out += ['  ' + b for b in bad]
out.append(f'backticked strings without a tag: {len(untagged)}')
out += ['  ' + repr(u.group(0)[:80]) for u in untagged]
out.append(f'distinct files opened for the check: {len(cache)}')
out += ['  ' + p.replace(REPO + '/', '').replace(SP + '/', 'SP/') for p in sorted(cache)]
out.append('RESULT: ' + ('ALL TAGS FOUND' if not bad and not untagged else 'PROBLEMS'))
with open(f'{A}/paper/check_note_v1_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
