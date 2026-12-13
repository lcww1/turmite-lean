#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): privacy counts on files that are to be placed or committed.
COUNTS ONLY: no name of an untracked file or entry of the original checkout is printed. Starts two read-only git
processes in the ORIGINAL checkout (`ls-files --others --exclude-standard`, `status --porcelain`); reads the archived
private list, my agent-id file and the files examined; writes nothing.
Keys: (1) the exact repository-relative path of an untracked file of the original checkout (the archived private list
and the further untracked files there now); (2) the exact name of an untracked status entry there that holds a slash
or a dot; (3) for an entry that is a bare directory word, that word followed by a slash and a name character; (4) the
subagent's agent id; (5) strings of the shape of an e-mail address, by domain; (6) the id-carrying opening tag of
pasted content.
usage: python3 -I privacy_counts_lvs.py <root directory> <file with one relative path per line>"""
import os, re, subprocess, sys
ORIG = '/Users/liamwelsh/Claude/turmite-lean'
ARCLIST = '/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/m2-p3-north-edge-history-forcing-audit-2026-12-12/baseline_pnf/untracked.sha256'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
root = sys.argv[1].rstrip('/') + '/'
paths = [l.rstrip('\n') for l in open(sys.argv[2], encoding='utf-8') if l.strip()]
og = lambda *a: subprocess.run(['git', '--no-optional-locks', '-C', ORIG, *a], check=True, capture_output=True).stdout
listed = [l.rstrip('\n').split('  ', 1)[1] for l in open(ARCLIST, encoding='utf-8') if l.strip()]
onow = [n for n in og('ls-files', '--others', '--exclude-standard', '-z').decode('utf-8', 'surrogateescape').split('\0') if n]
entries = [l[3:].rstrip('/') for l in og('status', '--porcelain').decode('utf-8', 'surrogateescape').splitlines() if l.startswith('?? ')]
agent = []
for _f in ('review_lvs/agent_id.txt', 'review_pnf/agent_id.txt', 'review_neh/agent_id.txt'):
    if os.path.exists(SP + _f):
        agent += open(SP + _f, encoding='utf-8').read().split()
agent = sorted(set(a for a in agent if re.fullmatch(r'[0-9a-f]{12,}', a)))
k1 = [f.encode('utf-8', 'surrogateescape') for f in set(listed) | set(onow)]
k2 = [e.encode('utf-8', 'surrogateescape') for e in entries if '/' in e or '.' in e]
k3 = [re.compile(re.escape(e.encode('utf-8', 'surrogateescape')) + rb'/[A-Za-z0-9_]') for e in entries if '/' not in e and '.' not in e]
mail = re.compile(rb'[A-Za-z0-9._%+-]+@([A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,})')
paste = re.compile(rb'<pasted_content[ _-]')
print('original checkout (read-only): names in the archived private list %d | untracked files there now %d | untracked status entries %d (keys: %d paths or file names, %d bare directory words) | agent-id keys: %d | files examined: %d' % (
    len(listed), len(onow), len(entries), len(k2), len(k3), len(agent), len(paths)))
tot = [0] * 6; doms = {}; where = {}; size = 0
for p in paths:
    b = open(root + p, 'rb').read(); size += len(b)
    n = [sum(b.count(k) for k in k1), sum(b.count(k) for k in k2), sum(len(r.findall(b)) for r in k3),
         sum(b.count(a.encode()) for a in agent), 0, len(paste.findall(b))]
    for m in mail.finditer(b):
        n[4] += 1; d = m.group(1).decode('ascii', 'replace').lower(); doms[d] = doms.get(d, 0) + 1
    for i in range(6): tot[i] += n[i]
    if n[0] or n[1] or n[2] or n[3] or n[5]: where[p] = n
print('bytes examined: %d' % size)
print('(1) exact paths of untracked files of the original checkout: %d' % tot[0])
print('(2) exact names of its untracked entries: %d' % tot[1])
print('(3) paths under a bare directory entry of its: %d' % tot[2])
print('(4) the subagent\'s agent id: %d' % tot[3])
print('(5) strings shaped like an e-mail address: %d, by domain: %s' % (tot[4], sorted(doms.items())))
print('(6) id-carrying pasted-content tags: %d' % tot[5])
for p, v in sorted(where.items()):
    print('   %s  %s' % (v, p))
