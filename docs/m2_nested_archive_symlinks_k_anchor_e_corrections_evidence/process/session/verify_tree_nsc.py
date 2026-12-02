#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): read-only check of the working tree before the
commit.
Usage: python3 -I verify_tree_nsc.py <my staging manifest> <LAST map file>
<LAST map file>: lines "repository-relative path<TAB>scratch source" for the files the subagent placed (the report
file among them; the manifest excluded). Checks: my staged files placed and identical (sha256, size, mode 644); the
five files of focused/ identical to the production run's destination in scratch and to the digests of the base
commit's blobs; the remaining evidence files are exactly the LAST files and the manifest; each LAST file against its
scratch source; the manifest against every other evidence file; no link, no executable bit, no forbidden suffix, no
pasted-content tag.
Reads files under the repository's docs/ and the scratchpad; writes nothing."""
import hashlib, os, stat, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
EV = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
REP = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md'
MAN = EV + '/MANIFEST.sha256'
FIVE = {  # sha256 of the base commit's blobs under docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/ at c03ea00f (my comparison record of 2026-12-02)
    'toolchain.txt': '20f42f89', 'plateau_slide_failure_kernel_identities.txt': 'd117ca66',
    'plateau_slide_failure_kernel_axiom_audit.txt': 'a2fa0f9a', 'plateau_slide_failure_kernel_declarations.txt': '0e9c2458',
    'plateau_slide_failure_theorem_statements.txt': '4510d328'}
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
five = {EV + '/focused/' + f for f in FIVE}
okf = 0
for f, pre in FIVE.items():
    q = REPO + '/' + EV + '/focused/' + f; s = SP + '/nsc_run/focused_out/' + f
    good = os.path.isfile(q) and open(q, 'rb').read() == open(s, 'rb').read() and sha(open(q, 'rb').read()).startswith(pre)
    okf += good
    if not good: print('   focused output differs:', f)
print('the five files of focused/: identical to the production run\'s destination and to the base blobs\' digests: %d of %d' % (okf, len(FIVE)))
files, dirs = [], []
for dp, dn, fn in os.walk(REPO + '/' + EV):
    dirs.append(dp)
    for f in fn: files.append(os.path.relpath(os.path.join(dp, f), REPO))
print('files under focused/: %d (expect exactly the five)' % sum(1 for f in files if f.startswith(EV + '/focused/')))
print('evidence folder: %d files in %d directories | links: %d | files not mode 644: %d | directories not mode 755: %d' % (
    len(files), len(dirs), sum(1 for f in files if os.path.islink(REPO + '/' + f)),
    sum(1 for f in files if stat.S_IMODE(os.lstat(REPO + '/' + f).st_mode) != 0o644),
    sum(1 for d in dirs if stat.S_IMODE(os.stat(d).st_mode) != 0o755)))
print('forbidden suffix or .DS_Store: %s' % [f for f in files if f.endswith(('.lean', '.olean', '.ilean', '.ndjson', '.DS_Store', '.sh', '.dmg', '.sparseimage'))])
print('empty files: %s' % sorted(f[len(EV) + 1:] for f in files if os.path.getsize(REPO + '/' + f) == 0))
tagged = [f for f in files + [REP] if os.path.isfile(REPO + '/' + f) and b'pasted_content id' in open(REPO + '/' + f, 'rb').read()]
print('files holding a pasted-content tag id (expect none): %s' % tagged)
LAST = dict(l.split('\t') for l in open(sys.argv[2], encoding='utf-8').read().splitlines() if l.strip())
rep_src = LAST.pop(REP, None)
src_path = lambda s: s if s.startswith('/') else SP + '/' + s
print('the report file is in the last map: %s | placed and identical to its scratch source %s: %s' % (rep_src is not None, rep_src, rep_src is not None and os.path.isfile(REPO + '/' + REP) and open(REPO + '/' + REP, 'rb').read() == open(src_path(rep_src), 'rb').read()))
extra = sorted(set(files) - set(man))   # the subagent's map lists its own files, the five of focused/ among them
print('the five files of focused/ are in the last map: %d of 5' % len(five & set(LAST)))
print('evidence files that are not mine: %d' % len(extra))
print('   they are exactly the planned last files and the manifest: %s' % (set(extra) == set(LAST) | {MAN}))
for p in sorted(set(extra) - set(LAST) - {MAN}): print('   NOT PLANNED:', p)
for p in sorted((set(LAST) | {MAN}) - set(extra)): print('   PLANNED BUT ABSENT:', p)
nident = 0
for p, s in LAST.items():
    if not os.path.isfile(REPO + '/' + p): print('   MISSING', p); continue
    a = open(REPO + '/' + p, 'rb').read(); b = open(src_path(s), 'rb').read()
    rel = 'identical to' if a == b else ('a PREFIX of (the log went on)' if b.startswith(a) else 'DIFFERENT from')
    nident += rel == 'identical to'
    if rel != 'identical to': print('   %-58s %7d bytes, sha256 %s, %s %s' % (p[len(EV) + 1:], len(a), sha(a)[:12], rel, s))
print('last files: %d | identical to their scratch sources: %d (every other one is printed above)' % (len(LAST), nident))
inv = open(REPO + '/' + MAN, encoding='utf-8').read()
rows = [l.split(None, 2) for l in inv.splitlines()]
badinv = 0
for h, size, rel in rows:
    b = open(REPO + '/' + EV + '/' + rel, 'rb').read()
    if sha(b) != h or len(b) != int(size): badinv += 1; print('   manifest line does not match:', rel)
print('manifest: %d lines, sha256 %s | lines not matching their file: %d | covers exactly the other evidence files: %s | sorted by path: %s' % (
    len(rows), sha(inv.encode()), badinv, {EV + '/' + r[2] for r in rows} == set(files) - {MAN}, [r[2] for r in rows] == sorted(r[2] for r in rows)))
print('evidence bytes: %d | report bytes: %d' % (sum(os.path.getsize(REPO + '/' + f) for f in files), os.path.getsize(REPO + '/' + REP)))
