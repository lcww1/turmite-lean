"""Phase 4: check every citation of a declaration by file and line in a Markdown text (text processing only; starts
no process).

Usage: python3 -I cite_check.py <text.md>
A citation is `NAME` (`PATH:LINE`) with PATH a repository path, or with PATH one of VisitCount.lean and
ShortestGap.lean (the two new modules). The check: the cited line of the file holds the last component of NAME as a
whole identifier. A file under TurmiteLean/ is opened only if it is one of the two new modules or is listed in the
list of Lean files outside the closed modules. Exit status 1 if any citation fails.
"""
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SHORT = {
    'VisitCount.lean': 'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
    'ShortestGap.lean': 'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
}
LIST = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv_inputs_open/lean_files_no_replay.txt'
with open(LIST, encoding='utf-8') as f:
    allowed = set(l.strip() for l in f if l.strip())
allowed.update(SHORT.values())

path = sys.argv[1]
with open(path, encoding='utf-8') as f:
    text = f.read()
cite_re = re.compile(r'`([^`\s]+)`\s+\(`([^`\s]+):(\d+)`[);,]')
cache = {}
ok = fail = 0
out = []
for m in cite_re.finditer(text):
    name, rel, line = m.group(1), m.group(2), int(m.group(3))
    rel = SHORT.get(rel, rel)
    where = text.count('\n', 0, m.start()) + 1
    if rel.startswith('TurmiteLean/') and rel not in allowed:
        fail += 1
        out.append('FAIL text line %d: %s not in the allowed list' % (where, rel))
        continue
    full = os.path.join(REPO, rel)
    if rel not in cache:
        if not os.path.isfile(full):
            cache[rel] = None
        else:
            with open(full, encoding='utf-8') as f:
                cache[rel] = f.read().split('\n')
    src = cache[rel]
    if src is None or not (1 <= line <= len(src)):
        fail += 1
        out.append('FAIL text line %d: %s:%d missing' % (where, rel, line))
        continue
    last = name.rsplit('.', 1)[-1] if not name.endswith('.') else name
    pat = r"(?<![A-Za-z0-9_'.])" + re.escape(last) + r"(?![A-Za-z0-9_'])"
    if re.search(pat, src[line - 1]):
        ok += 1
        out.append('OK   text line %d: %s at %s:%d | %s' % (where, name, rel, line, src[line - 1].strip()[:90]))
    else:
        fail += 1
        out.append('FAIL text line %d: %s not at %s:%d | %s' % (where, name, rel, line, src[line - 1].strip()[:90]))
for o in out:
    print(o)
print('citations checked:', ok + fail, '| OK:', ok, '| FAIL:', fail)
print('distinct files read:', len([k for k, v in cache.items() if v is not None]))
sys.exit(1 if fail else 0)
