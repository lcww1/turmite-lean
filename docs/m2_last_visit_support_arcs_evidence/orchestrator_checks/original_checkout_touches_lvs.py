#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): count the subagent's submitted tool inputs that name the
ORIGINAL checkout or a protected tree. Reads a COPY of its record; prints counts and shortened heads only.
usage: python3 -I original_checkout_touches_lvs.py <jsonl> <ISO start>"""
import json, re, sys
p, start = sys.argv[1:3]
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
PAT = {'original checkout': re.compile(r'/Users/liamwelsh/Claude/turmite-lean'),
       'Turmites': re.compile(r'/Users/liamwelsh/Claude/Turmites'), 'vant-hunts': re.compile(r'/Users/liamwelsh/Claude/vant-hunts'),
       '.codex outside the worktree': re.compile(r'/Users/liamwelsh/\.codex/(?!worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean)'),
       '.claude': re.compile(r'/Users/liamwelsh/\.claude')}
seen = set(); n = 0; hits = {k: [] for k in PAT}
for line in open(p, encoding='utf-8'):
    try: e = json.loads(line)
    except Exception: continue
    if e.get('type') != 'assistant' or (e.get('timestamp') or '') < start: continue
    for b in (e.get('message') or {}).get('content') or []:
        if not isinstance(b, dict) or b.get('type') != 'tool_use': continue
        if b.get('id') in seen: continue
        seen.add(b.get('id')); n += 1
        s = json.dumps(b.get('input'), ensure_ascii=False)
        for k, r in PAT.items():
            if r.search(s): hits[k].append((e.get('timestamp'), b.get('name'), re.sub(r'[0-9a-f]{17}', '<id>', s[:160])))
print('tool calls since %s: %d' % (start, n))
for k, v in hits.items():
    print('%-28s %d' % (k + ':', len(v)))
    for h in v[:8]: print('    ', h)
