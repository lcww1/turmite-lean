#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): privacy counts on files that are to be placed or
committed. COUNTS ONLY: no name of an author-owned untracked file or entry is printed. Starts one process
(`git status --porcelain`, read-only); reads my baseline list of the author's untracked files, my agent-id file and
the files examined; writes nothing.
Keys: (1) the exact repository-relative path of one of the author's untracked files (baseline list); (2) the exact
name of one of the author's untracked status entries that holds a slash or a dot; (3) for an entry that is a bare
directory word, that word followed by a slash and a name character; (4) the subagent's agent id; (5) strings of the
shape of an e-mail address, by domain; (6) the id-carrying opening tag of pasted content.
usage: python3 -I privacy_counts_neh.py <root directory> <file with one relative path per line>
       (root = /Users/liamwelsh/Claude/turmite-lean for placed files, or a staging root)"""
import re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
root = sys.argv[1].rstrip('/') + '/'
paths = [l.rstrip('\n') for l in open(sys.argv[2], encoding='utf-8') if l.strip()]
OWN = ('TurmiteLean/Highways/PlateauNorthEdgeHistory', 'docs/m2_north_edge_history_shortest_gap', 'scripts/plateau_north_edge_history')
st = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True, text=True).stdout.splitlines()
entries = [l[3:].rstrip('/') for l in st if l.startswith('?? ') and not l[3:].startswith(OWN)]
files = [l.split('  ', 1)[1].rstrip('\n') for l in open(SP + 'baseline_neh/untracked.sha256', encoding='utf-8')]
import os
agent = []
for _f in ('review_neh/agent_id.txt', 'review_fcv/agent_id.txt'):   # this round (once it exists) and the previous round
    if os.path.exists(SP + _f):
        agent += open(SP + _f, encoding='utf-8').read().split()
agent = [a for a in agent if re.fullmatch(r'[0-9a-f]{12,}', a)]
k1 = [f.encode() for f in set(files)]
k2 = [e.encode() for e in entries if '/' in e or '.' in e]
k3 = [re.compile(re.escape(e.encode()) + rb'/[A-Za-z0-9_]') for e in entries if '/' not in e and '.' not in e]
mail = re.compile(rb'[A-Za-z0-9._%+-]+@([A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,})')
paste = re.compile(rb'<pasted_content[ _-]')
print('status entries now: %d | of them the author\'s untracked entries: %d (keys: %d paths or file names, %d bare directory words) | untracked files in my baseline list: %d | agent-id keys: %d | files examined: %d' % (
    len(st), len(entries), len(k2), len(k3), len(files), len(agent), len(paths)))
tot = [0] * 6
doms = {}
where = {}
size = 0
for p in paths:
    b = open(root + p, 'rb').read()
    size += len(b)
    n = [sum(b.count(k) for k in k1), sum(b.count(k) for k in k2), sum(len(r.findall(b)) for r in k3),
         sum(b.count(a.encode()) for a in agent), 0, len(paste.findall(b))]
    for m in mail.finditer(b):
        n[4] += 1
        d = m.group(1).decode('ascii', 'replace').lower()
        doms[d] = doms.get(d, 0) + 1
    for i in range(6):
        tot[i] += n[i]
    if n[0] or n[1] or n[2] or n[3] or n[5]:
        where[p] = n
print('bytes examined: %d' % size)
print('(1) exact paths of the author\'s untracked files: %d' % tot[0])
print('(2) exact names of the author\'s untracked entries: %d' % tot[1])
print('(3) paths under a bare directory entry of the author\'s: %d' % tot[2])
print('(4) the subagent\'s agent id: %d' % tot[3])
print('(5) strings shaped like an e-mail address: %d, by domain: %s' % (tot[4], sorted(doms.items())))
print('(6) id-carrying pasted-content tags: %d' % tot[5])
for p, v in sorted(where.items()):
    print('   %s  %s' % (v, p))
