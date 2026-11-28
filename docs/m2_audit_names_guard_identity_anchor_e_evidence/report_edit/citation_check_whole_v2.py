"""citation_check_whole_v2.py -- Phase 3 step 2 (version 2: a C quotation is located on single lines first, and on windows of 2 or 3 lines only where no single line holds it, so that the offset printed is the exact one): the citation check of a WHOLE report text. Every tagged quotation
`quote`[M2:<repository path>:L] or [M2:<path>:L1-L2] is looked up at its cited line(s) of that file (white space
normalised across a line range); every `quote`[C:n] is looked up in the commission's verbatim record, at the record
line n + d for ONE offset d common to all C tags (the record's lines before the commission), which the script finds
and prints. Prints, per tag, only the result (found / NOT found, and the lines holding the quotation if it is not at
the cited one), never a source line; refuses to open any of the six closed Parity modules. Tags not preceded by a
backtick quotation are counted and listed by position. Read only.
Usage: python3 -I citation_check_whole.py REPO TEXT COMMISSION_RECORD
"""
import os, re, sys

REPO, TEXT, CREC = sys.argv[1:4]
CLOSED = {'TurmiteLean/Parity/' + n + '.lean' for n in ('BlankReplayCandidates', 'BlankReplayCorrespondence',
          'BlankReplayCoverage', 'BlankReplayObservation', 'BlankReplayState', 'ReplayTraversal')}
norm = lambda s: ' '.join(s.split())
text = open(TEXT, encoding='utf-8').read()
quoted = re.compile(r'`([^`]+)`\[(M2:([^\]:]+):(\d+)(?:-(\d+))?|C:(\d+)(?:-(\d+))?)\]')
anytag = re.compile(r'\[(?:M2:[^\]:]+:\d+(?:-\d+)?|C:\d+(?:-\d+)?)\]')
hits = list(quoted.finditer(text))
spans = {m.span(2) for m in hits}
bare = [(text[:m.start()].count('\n') + 1, m.group(0)) for m in anytag.finditer(text)
        if (m.start() + 1, m.end() - 1) not in spans]
files, fails, kinds = {}, [], {'M2 Lean': 0, 'M2 docs': 0, 'C': 0}


def lines_of(path):
    if path not in files:
        assert path not in CLOSED, f'refused: {path} is a closed module'
        files[path] = open(os.path.join(REPO, path), encoding='utf-8').read().split('\n')
    return files[path]


crec = open(CREC, encoding='utf-8').read().split('\n')
cfull = [norm(l) for l in crec]
c_tags = []
for m in hits:
    q, line_no = m.group(1), text[:m.start()].count('\n') + 1
    if m.group(3):
        path, a = m.group(3), int(m.group(4))
        b = int(m.group(5) or a)
        kind = 'M2 docs' if path.startswith('docs/') else 'M2 Lean'
        kinds[kind] += 1
        ls = lines_of(path)
        ok = norm(q) in norm(' '.join(ls[a - 1:b]))
        if not ok:
            where = [k + 1 for k, l in enumerate(ls) if norm(q) in norm(l)]
            fails.append(f'text line {line_no}: [{m.group(2)}] NOT found at the cited line(s); single lines holding it: {where}')
    else:
        kinds['C'] += 1
        n = int(m.group(6))
        nb = int(m.group(7) or n)
        cand = set()
        for span in range(0, 3):
            for start in range(len(crec)):
                if norm(q) in norm(' '.join(crec[start:start + 1 + span])):
                    cand.add(start + 1 - n)
            if cand:
                break
        c_tags.append((line_no, m.group(2), q, cand))
common = None
for _, _, _, cand in c_tags:
    common = set(cand) if common is None else common & cand
d = min(common, key=abs) if common else None
for line_no, tag, q, cand in c_tags:
    if d is None or d not in cand:
        fails.append(f'text line {line_no}: [{tag}] not at a common offset (offsets where the quotation stands: {sorted(cand)[:6]})')
total = sum(kinds.values())
print(f'{TEXT}: {total} tagged quotations ({kinds["M2 Lean"]} of Lean sources in {len([p for p in files if not p.startswith("docs/")])} '
      f'files, {kinds["M2 docs"]} of docs/ files, {kinds["C"]} of the commission)')
print(f'commission record {CREC}: {len(crec)} lines; the offset common to all {len(c_tags)} C tags: '
      f'{d if d is not None else "NONE"} (record line = commission line + offset); candidates in common: {sorted(common) if common else []}')
print(f'tags not preceded by a backtick quotation: {len(bare)}' + (f' -- at text lines {[b[0] for b in bare]}: {[b[1] for b in bare]}' if bare else ''))
print(f'failures: {len(fails)}')
for f in fails:
    print('  ' + f)
print('RESULT: ' + ('ALL QUOTATIONS FOUND' if not fails and d is not None else 'FAILURES'))
sys.exit(0 if not fails and d is not None else 1)
