#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): check the declaration citations of the report's text. A citation has the shape
`name` (`path/File.lean:N`); for each one, line N of the named repository file must hold the name as a whole word (the name as cited, or its last component not preceded by a dot).
Also lists the citations whose file is one of the two new modules, and prints every citation that fails.
Reads the text and the cited files (never a Replay module: a citation naming one stops the script); writes nothing.
usage: python3 -I decl_cite_check_lvs.py <text file>"""
import re, sys
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
text = open(sys.argv[1], encoding='utf-8').read()
flat = re.sub(r'\s+', ' ', text)
# corrected 2026-12-13 after the subagent's count of 58: a name may hold letters outside ASCII (one cited name ends in a
# Greek letter); the first version, kept beside this one, accepted ASCII names only and so counted 57
pat = re.compile(r'`([^\W\d][\w.\']*)` \(`((?:TurmiteLean|scripts)/[A-Za-z0-9_/]+\.lean):(\d+)`\)')
found = pat.findall(flat)
ok, bad, own, files = 0, [], 0, {}
for name, path, n in found:
    if 'Replay' in path:
        sys.exit('a citation names a closed module: stopped')
    if path not in files:
        files[path] = open(REPO + path, encoding='utf-8').read().split('\n')
    lines = files[path]
    n = int(n)
    short = name.split('.')[-1]
    line = lines[n - 1] if 1 <= n <= len(lines) else ''
    if re.search(r'(?<![\w\'])' + re.escape(name) + r'(?![\w\'])', line) or \
       re.search(r'(?<![\w.\'])' + re.escape(short) + r'(?![\w\'])', line):
        ok += 1
    else:
        bad.append((name, path, n, line[:120]))
    if 'PlateauLastVisitSupportArcs' in path:
        own += 1
print('citations of the shape `name` (`file.lean:N`): %d | distinct (name, file, line): %d | distinct files: %d' % (
    len(found), len(set(found)), len(files)))
print('line N holds the name as a whole word: %d | not: %d | citations into the two new modules: %d' % (ok, len(bad), own))
for b in bad:
    print('   NOT FOUND: %s at %s:%d -> %r' % b)
for path in sorted(files):
    print('   %-66s %d' % (path, sum(1 for f in found if f[1] == path)))
