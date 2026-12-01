#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): read-only check of the working tree before the commit.
Usage: python3 -I verify_tree_psf.py <my staging manifest> <LAST map file>
<LAST map file>: lines "repository-relative path<TAB>scratch source" for the files the subagent added after my
placement (the inventory and the report file excluded from the evidence count). Checks: my staged files placed and
identical (sha256, size, mode 644); the 19 evidence files present after the two runs of record (the fourteen outputs
and the five files of focused/) unchanged (hash list review_psf/ev_files_after_phase3.sha256); the
remaining evidence files are exactly the LAST files and the inventory; each LAST file against its scratch source;
the inventory against every other evidence file; no link, no executable bit, no forbidden suffix.
Reads files under the repository's docs/ and the scratchpad; writes nothing."""
import hashlib, os, stat, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
EV = 'docs/m2_plateau_mask_arcs_slide_failure_evidence'
REP = 'docs/m2_plateau_mask_arcs_slide_failure_report.md'
INV = EV + '/process/inventory.txt'
def sha(b): return hashlib.sha256(b).hexdigest()
man = {}
for l in open(sys.argv[1], encoding='utf-8').read().splitlines():
    h, size, rest = l.split('  ', 2)
    man[rest.split('  <-  ')[0]] = (h, int(size))
bad = 0
for p, (h, size) in man.items():
    q = REPO + '/' + p
    ok = os.path.isfile(q) and not os.path.islink(q)
    if ok:
        b = open(q, 'rb').read()
        ok = sha(b) == h and len(b) == size and stat.S_IMODE(os.stat(q).st_mode) == 0o644
    if not ok:
        bad += 1; print('   DIFFERS from my manifest:', p)
print('my manifest: %d files | placed and identical (sha256, size, mode 644): %d' % (len(man), len(man) - bad))
old = {}
for l in open(SP + '/review_psf/ev_files_after_phase3.sha256', encoding='utf-8').read().splitlines():
    h, p = l.split('  ', 1)
    old[p] = h
badold = [p for p, h in old.items() if not os.path.isfile(REPO + '/' + p) or sha(open(REPO + '/' + p, 'rb').read()) != h]
print('evidence files present after the runs of record: %d | unchanged now: %d %s' % (len(old), len(old) - len(badold), badold[:5]))
files, dirs = [], []
for dp, dn, fn in os.walk(REPO + '/' + EV):
    dirs.append(dp)
    for f in fn: files.append(os.path.relpath(os.path.join(dp, f), REPO))
print('evidence folder: %d files in %d directories | links: %d | files not mode 644: %d | directories not mode 755: %d' % (
    len(files), len(dirs), sum(1 for f in files if os.path.islink(REPO + '/' + f)),
    sum(1 for f in files if stat.S_IMODE(os.lstat(REPO + '/' + f).st_mode) != 0o644),
    sum(1 for d in dirs if stat.S_IMODE(os.stat(d).st_mode) != 0o755)))
print('forbidden suffix or .DS_Store: %s' % [f for f in files if f.endswith(('.lean', '.olean', '.ilean', '.ndjson', '.DS_Store'))])
print('empty files: %s' % sorted(f[len(EV) + 1:] for f in files if os.path.getsize(REPO + '/' + f) == 0))
LAST = dict(l.split('\t') for l in open(sys.argv[2], encoding='utf-8').read().splitlines() if l.strip())
rep_src = LAST.pop(REP, None)
src_path = lambda s: s if s.startswith('/') else SP + '/' + s
print('the report file is in the last map: %s | placed and identical to its scratch source %s: %s' % (rep_src is not None, rep_src, rep_src is not None and os.path.isfile(REPO + '/' + REP) and open(REPO + '/' + REP, 'rb').read() == open(src_path(rep_src), 'rb').read()))
extra = sorted(set(files) - set(man) - set(old))
print('evidence files neither mine nor of the runs of record: %d' % len(extra))
print('   they are exactly the planned last files and the inventory: %s' % (set(extra) == set(LAST) | {INV}))
for p in sorted(set(extra) - set(LAST) - {INV}): print('   NOT PLANNED:', p)
nident = 0
for p, s in LAST.items():
    if not os.path.isfile(REPO + '/' + p): print('   MISSING', p); continue
    a = open(REPO + '/' + p, 'rb').read(); b = open(s if s.startswith('/') else SP + '/' + s, 'rb').read()
    rel = 'identical to' if a == b else ('a PREFIX of (the log went on)' if b.startswith(a) else 'DIFFERENT from')
    nident += rel == 'identical to'
    if rel != 'identical to': print('   %-58s %7d bytes, sha256 %s, %s %s' % (p[len(EV) + 1:], len(a), sha(a)[:12], rel, s))
print('last files: %d | identical to their scratch sources: %d (every other one is printed above)' % (len(LAST), nident))
inv = open(REPO + '/' + INV, encoding='utf-8').read()
rows = [l.split(None, 2) for l in inv.splitlines()]
badinv = 0
for h, size, rel in rows:
    b = open(REPO + '/' + EV + '/' + rel, 'rb').read()
    if sha(b) != h or len(b) != int(size): badinv += 1; print('   inventory line does not match:', rel)
print('inventory: %d lines, sha256 %s | lines not matching their file: %d | covers exactly the other evidence files: %s | sorted by path: %s' % (
    len(rows), sha(inv.encode()), badinv, {EV + '/' + r[2] for r in rows} == set(files) - {INV}, [r[2] for r in rows] == sorted(r[2] for r in rows)))
print('evidence bytes: %d | report bytes: %d' % (sum(os.path.getsize(REPO + '/' + f) for f in files), os.path.getsize(REPO + '/' + REP)))
