#!/usr/bin/env python3
"""Orchestrator: bounded audit of one phase of the subagent's transcript copy, judged on the SUBMITTED tool inputs
(wireToolInputs). Prints counts and shortened heads only. Usage: python3 -I audit_phase.py <jsonl> <ISO start>"""
import json, re, sys
from collections import OrderedDict
path, start = sys.argv[1], sys.argv[2]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
def short(s): return re.sub(r'\s+', ' ', (s or '').replace(SP, 'SP').replace(REPO, 'REPO'))
calls = OrderedDict(); per = OrderedDict(); errs = []
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    msg = r.get('message') or {}; c = msg.get('content')
    if not isinstance(c, list): continue
    w = r.get('wireToolInputs') or {}
    for b in c:
        if not isinstance(b, dict): continue
        if b.get('type') == 'tool_use' and b['id'] not in calls:
            calls[b['id']] = (ts, b.get('name'), w.get(b['id']) or b.get('input') or {}); per.setdefault(msg.get('id'), []).append(b['id'])
        if b.get('type') == 'tool_result' and b.get('is_error'): errs.append((b.get('tool_use_id'), ts))
kinds = {}
for v in calls.values(): kinds[v[1]] = kinds.get(v[1], 0) + 1
print('tool calls since %s: %d %s' % (start[11:], len(calls), dict(sorted(kinds.items()))))
print('messages with more than one tool call:', [[calls[i][1] for i in ids] for ids in per.values() if len(ids) > 1])
print('error-flagged results:', [(calls[i][0][11:19], calls[i][1]) for i, _ in errs if i in calls])
bash = [(v[0], v[2].get('command', '')) for v in calls.values() if v[1] == 'Bash']
LEAD = 'cd ' + REPO + ' && '
print('Bash: %d | without the leading cd: %d | with another cd: %d' % (len(bash), sum(1 for _, c in bash if not c.startswith(LEAD)), sum(1 for _, c in bash if re.search(r'(?:^|&&|;|\(|\n)\s*cd\s', c[len(LEAD):]))))
def strip(c): return re.sub(r"<<-?\s*'?(\w+)'?.*?\n\1\b", ' ', c, flags=re.S)
print('lake/lean runs: %d | network: %d | git mutations: %d | rm: %d | python without -I: %d' % (
    sum(1 for _, c in bash if re.search(r'(?:^|[;&|(]\s*|nice -n \d+ |env )(?:\S*/)?(lake|lean)\s', strip(c[len(LEAD):]))),
    sum(1 for _, c in bash if re.search(r'(?:^|[;&|(]\s*)(ssh|scp|curl|wget|sftp)\s', strip(c))),
    sum(1 for _, c in bash if re.search(r'git -C \S+ (add|commit|push|tag|switch|checkout|reset|stash|restore|merge|rebase|rm|mv|clean|config|branch -[dDmM])\b', strip(c))),
    sum(1 for _, c in bash if re.search(r'(?:^|[;&|(]\s*)rm\s', strip(c[len(LEAD):]))),
    sum(1 for _, c in bash if re.search(r'(?:^|[;&|(]\s*)python3?\s+(?!-I)', strip(c[len(LEAD):])))))
print('commands that write into the repository (cp/mv/mkdir/install with a repository destination, git add/commit, the verifier):')
for ts, c in bash:
    body = c[len(LEAD):] if c.startswith(LEAD) else c
    s = strip(body)
    dest = re.search(r'(?:^|[;&|]\s*)(cp|mv|mkdir|install)\s[^;&|]*?\s"?(' + re.escape(REPO) + r'/[^\s";&|]*)"?\s*(?:$|[;&|])', s)
    if dest or re.search(r'git -C \S+ (add|commit)\b', s) or 'verify_parity.sh' in s:
        alone = not re.search(r'&&|;|\|', s.replace('2>&1', ''))
        print('   %s alone=%-5s %s' % (ts[11:19], alone, short(s)[:170]))
wr = [(v[0][11:19], v[1], short(v[2].get('file_path', ''))) for v in calls.values() if v[1] in ('Write', 'Edit')]
print('Write/Edit: %d | outside its scratch and the two new repository directories: %s' % (len(wr), [x for x in wr if not (x[2].startswith('SP/vrc/') or x[2].startswith('REPO/TurmiteLean/Highways/PlateauTerminalSliding/') or x[2].startswith('REPO/scripts/plateau_terminal_sliding/'))]))
rd = [short(v[2].get('file_path', '')) for v in calls.values() if v[1] == 'Read']
print('Read: %d | under review_vrc: %s | closed modules: %d' % (len(rd), sorted(set(p.rsplit('/', 1)[-1] for p in rd if '/review_vrc/' in p)), sum(1 for p in rd if re.search(r'BlankReplay|ReplayTraversal', p))))
