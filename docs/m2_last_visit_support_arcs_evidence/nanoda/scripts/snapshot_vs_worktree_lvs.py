#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compare the source snapshot of an exporter-and-nanoda run
(manifests/snapshot.sha256: sha256, two spaces, path relative to the snapshot root) with the worktree's files now
and with the baseline commit's blobs. Reads the manifest, hashes the snapshot files and the worktree files of the
same paths (never displays content; the closed module in the closure is hashed like every other file), and starts
one read-only git process (`ls-tree -r` of the baseline). Writes nothing.
usage: python3 -I snapshot_vs_worktree_lvs.py <workspace of the run>"""
import datetime, hashlib, os, subprocess, sys
W = sys.argv[1].rstrip('/')
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
print('time', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'), '| workspace', W.split('/scratchpad/')[-1])
rows = [l.split('  ', 1) for l in open(W + '/manifests/snapshot.sha256', encoding='utf-8').read().split('\n') if l.strip()]
tree = {}
for l in subprocess.run(['git', '--no-optional-locks', '-C', WT, 'ls-tree', '-r', BASE], capture_output=True, text=True, check=True).stdout.split('\n'):
    if l:
        meta, path = l.split('\t', 1); tree[path] = meta.split()[2]
def blobid(p):
    d = open(p, 'rb').read(); return hashlib.sha1(b'blob %d\0' % len(d) + d).hexdigest()
n_snap = n_wt = n_base = 0; untracked = []; bad = []
for h, rel in rows:
    sp = W + '/snapshot/' + rel
    if not os.path.isfile(sp): bad.append(('no snapshot file', rel)); continue
    n_snap += sha(sp) == h
    wp = WT + '/' + rel
    if os.path.isfile(wp) and sha(wp) == h: n_wt += 1
    else: bad.append(('differs from the worktree file', rel))
    if rel in tree:
        n_base += blobid(sp) == tree[rel]
        if blobid(sp) != tree[rel]: bad.append(('differs from the baseline blob', rel))
    else: untracked.append((rel, h))
print('snapshot manifest lines: %d | snapshot files with the manifest digest: %d | equal to the worktree file now: %d' % (len(rows), n_snap, n_wt))
print('tracked at %s: %d, of them equal to the baseline blob: %d | not tracked at the baseline: %d' % (BASE[:8], len(rows) - len(untracked), n_base, len(untracked)))
for rel, h in untracked:
    print('   not tracked at the baseline: %s  sha256 %s' % (rel, h))
for why, rel in bad:
    print('   LOOK: %s: %s' % (why, rel if 'Replay' not in rel else '(a closed module)'))
