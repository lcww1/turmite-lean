#!/usr/bin/env python3
"""Orchestrator (lvs, commission BA): READ-ONLY state of the ORIGINAL checkout and of the private baseline.
Verifies the archived private list (its own sha256, and its line in the archive's SHA256SUMS), re-hashes exactly its
listed files in list order (the content-list method), counts the other untracked files (aggregate only) and prints
the git facts the commission asks to verify. Names of untracked files are never printed. Writes two files into the
output folder (which must exist): <label>_rehash_PRIVATE.sha256 and <label>_extras_PRIVATE.sha256.
usage: python3 -I original_checkout_state_lvs.py <label> <output folder>"""
import hashlib, os, subprocess, sys, time
label, outdir = sys.argv[1:3]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
ARC = '/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/m2-p3-north-edge-history-forcing-audit-2026-12-12'
LIST = ARC + '/baseline_pnf/untracked.sha256'
EXP = 'e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c'
A = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'; P = '757cc56e45ef3dccad6243ed64e2ae40917d91c4'
def git(*a):
    return subprocess.run(['git', '-C', REPO, '--no-optional-locks'] + list(a), check=True, capture_output=True).stdout.decode('utf-8', 'surrogateescape')
def sha(b): return hashlib.sha256(b).hexdigest()
out1 = os.path.join(outdir, label + '_rehash_PRIVATE.sha256'); out2 = os.path.join(outdir, label + '_extras_PRIVATE.sha256')
assert not os.path.exists(out1) and not os.path.exists(out2)
print('taken', time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime()))
print('HEAD', git('rev-parse', 'HEAD').strip(), '| branch', git('branch', '--show-current').strip())
for c in (A, P):
    print('commit', c, '| type', git('cat-file', '-t', c).strip(), '| parents', git('rev-list', '--parents', '-n', '1', c).split()[1:], '| tree', git('rev-parse', c + '^{tree}').strip())
st = [l for l in git('status', '--porcelain=v1').split('\n') if l]
print('status entries: %d | untracked (??): %d | staged or tracked-modified: %d' % (len(st), sum(1 for l in st if l.startswith('?? ')), sum(1 for l in st if not l.startswith('?? '))))
print('staged paths:', len([l for l in git('diff', '--cached', '--name-only').split('\n') if l]), '| tracked paths differing from the index:', len([l for l in git('diff', '--name-only').split('\n') if l]))
names = [l for l in git('ls-tree', '-r', '--name-only', A).split('\n') if l]
print('paths in the tree of a3d09ee7: %d | *.lean: %d | docs/m6_*: %d | under scripts/: %d' % (len(names), sum(1 for n in names if n.endswith('.lean')), sum(1 for n in names if n.startswith('docs/m6_')), sum(1 for n in names if n.startswith('scripts/'))))
print('tracked files in the index:', len([l for l in git('ls-files').split('\n') if l]))
print('lean-toolchain at a3d09ee7:', repr(git('cat-file', '-p', A + ':lean-toolchain')), '| working file identical:', open(REPO + '/lean-toolchain', 'rb').read() == git('cat-file', '-p', A + ':lean-toolchain').encode())
print('remote branches containing a3d09ee7: %d | containing 757cc56e: %d | tags at a3d09ee7: %d | local branches: %d | tags: %d | linked worktrees listed: %d' % (
    len([l for l in git('branch', '-r', '--contains', A).split('\n') if l]), len([l for l in git('branch', '-r', '--contains', P).split('\n') if l]),
    len([l for l in git('tag', '--points-at', A).split('\n') if l]), len([l for l in git('branch', '--format=%(refname)').split('\n') if l]), len([l for l in git('tag', '-l').split('\n') if l]),
    sum(1 for l in git('worktree', 'list', '--porcelain').split('\n') if l.startswith('worktree '))))
# the archived private list
lb = open(LIST, 'rb').read()
sums = [l for l in open(ARC + '/SHA256SUMS', encoding='utf-8').read().split('\n') if l.endswith('  baseline_pnf/untracked.sha256')]
print('archived private list: %d lines | its sha256 %s | equals the expected digest: %s | its line in the archive checksum list matches: %s' % (lb.count(b'\n'), sha(lb), sha(lb) == EXP, len(sums) == 1 and sums[0].split('  ')[0] == sha(lb)))
rows = []; ok = 0; missing = 0
for l in lb.decode('utf-8', 'surrogateescape').split('\n'):
    if not l: continue
    h, p = l.split('  ', 1)
    fp = os.path.join(REPO, p)
    if not os.path.isfile(fp) or os.path.islink(fp): missing += 1; rows.append('MISSING  %s\n' % p); continue
    hh = sha(open(fp, 'rb').read()); ok += (hh == h); rows.append('%s  %s\n' % (hh, p))
rb = ''.join(rows).encode('utf-8', 'surrogateescape'); open(out1, 'wb').write(rb)
print('re-hash of exactly the listed files: %d listed, %d with the listed content, %d missing | sha256 of the re-hash list %s | equals expected: %s' % (len(rows), ok, missing, sha(rb), sha(rb) == EXP))
listed = set(l.split('  ', 1)[1] for l in lb.decode('utf-8', 'surrogateescape').split('\n') if l)
others = [p for p in git('ls-files', '--others', '--exclude-standard', '-z').split('\0') if p]
extras = sorted(p for p in others if p not in listed)
erows = []
for p in extras:
    fp = os.path.join(REPO, p)
    erows.append('%s  %s\n' % (sha(open(fp, 'rb').read()) if os.path.isfile(fp) and not os.path.islink(fp) else 'NOT-A-REGULAR-FILE', p))
eb = ''.join(erows).encode('utf-8', 'surrogateescape'); open(out2, 'wb').write(eb)
mt = [os.lstat(os.path.join(REPO, p)).st_mtime for p in extras]
print('untracked files in all: %d | in the private list: %d | additional (aggregate): %d | sha256 of the additional-files list %s | newest modification among them %s' % (
    len(others), sum(1 for p in others if p in listed), len(extras), sha(eb), time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime(max(mt))) if mt else '-'))
os.chmod(out1, 0o444); os.chmod(out2, 0o444)
