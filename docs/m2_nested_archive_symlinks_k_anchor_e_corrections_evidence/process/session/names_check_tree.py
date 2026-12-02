#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): does any file under the given directories name one
of the author's untracked files or entries, or hold a pasted-content tag id? Reads the status (the only process it
starts: `git status --porcelain`), the scratch baseline list of the author's untracked files and every file under
the directories; writes nothing; prints counts and, for a file with a hit, its own path and the counts — never a
name of the author's.
usage: python3 -I names_check_tree.py <dir or file> [...]"""
import os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/'
st = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True, text=True).stdout.splitlines()
own = ('?? docs/m2_nested_archive_symlinks_k_anchor_e_corrections',)
entries = [l[3:].rstrip('/') for l in st if l.startswith('?? ') and not l.startswith(own)]
files = [l.split('  ', 1)[1].rstrip('\n') for l in open(SP + 'baseline_nsc/untracked.sha256', encoding='utf-8')]
keys_files = [f.encode() for f in files]
keys_entries = [e.encode() for e in entries if '/' in e]            # a bare top-level word is counted only with a path under it
bare = [e.encode() for e in entries if '/' not in e]
begin = re.compile(rb'^\?\? ', re.M)
paths = []
for a in sys.argv[1:]:
    if os.path.isfile(a): paths.append(a)
    for dp, dn, fn in os.walk(a):
        for f in fn: paths.append(os.path.join(dp, f))
tot = [0, 0, 0, 0, 0]; where = {}
for p in sorted(paths):
    b = open(p, 'rb').read()
    n = (len(begin.findall(b)), sum(b.count(k) for k in keys_files), sum(b.count(k) for k in keys_entries),
         sum(len(re.findall(re.escape(k) + rb'/[A-Za-z0-9_]', b)) for k in bare), b.count(b'pasted_content id'))
    for i, v in enumerate(n): tot[i] += v
    if any(n): where[p] = n
print('status entries now: %d | the author\'s untracked entries: %d | untracked files in the baseline list: %d | files examined: %d, bytes %d' % (
    len(st), len(entries), len(files), len(paths), sum(os.path.getsize(p) for p in paths)))
print('lines beginning with a status marker "?? ": %d' % tot[0])
print('occurrences of the exact path of one of the untracked files: %d' % tot[1])
print('occurrences of the exact name of one of the author\'s untracked entries (those with a slash): %d' % tot[2])
print('occurrences of a path under one of the author\'s bare top-level untracked entries: %d' % tot[3])
print('occurrences of a pasted-content tag id: %d' % tot[4])
for p, v in sorted(where.items()):
    print('   %s  %s' % (v, p.replace(SP, 'SP/')))
