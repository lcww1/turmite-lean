#!/usr/bin/env python3
"""Orchestrator: the submitted Bash commands and Read inputs of the subagent in a window, from a cp -L copy of its
record (submitted tool inputs only; no results, no text). usage: python3 -I p1_bash_dump.py <copy> <ISO start> <out>"""
import json, sys, re
copy, start, out = sys.argv[1:4]
SPP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
n = 0
closed = ['BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation', 'BlankReplayState', 'ReplayTraversal']
flags = []
with open(out, 'w', encoding='utf-8') as f:
    for line in open(copy, encoding='utf-8'):
        try: r = json.loads(line)
        except Exception: continue
        ts = r.get('timestamp', '')
        if ts < start or r.get('type') != 'assistant': continue
        for c in (r.get('message') or {}).get('content') or []:
            if not (isinstance(c, dict) and c.get('type') == 'tool_use'): continue
            i = c.get('input') or {}
            if c.get('name') == 'Bash':
                n += 1
                cmd = i.get('command', '')
                short = cmd.replace(SPP, 'SP').replace(REPO, 'REPO')
                f.write('=== %d %s bg=%s\n%s\n' % (n, ts[11:19], i.get('run_in_background', False), short))
                for name in closed:
                    if name in cmd: flags.append((n, ts[11:19], 'closed-name:' + name))
                if re.search(r'TurmiteLean/(Parity/)?(\*|\s|"|\'|$)', cmd) or re.search(r'TurmiteLean/Parity/?\s', cmd): flags.append((n, ts[11:19], 'dir-or-wildcard?'))
                if re.search(r'grep\s+-[A-Za-z]*r', cmd) or ' rg ' in cmd or re.search(r'\bfind\b', cmd): flags.append((n, ts[11:19], 'recursive-search?'))
                if 'review_' in cmd: flags.append((n, ts[11:19], 'review-folder?'))
                if '_evidence' in cmd: flags.append((n, ts[11:19], 'evidence-name?'))
                if re.search(r'#eval|#reduce|#check|lake |lean ', cmd): flags.append((n, ts[11:19], 'lean-word?'))
            elif c.get('name') == 'Read':
                f.write('=== READ %s %s offset=%s limit=%s\n' % (ts[11:19], (i.get('file_path') or '').replace(SPP, 'SP').replace(REPO, 'REPO'), i.get('offset'), i.get('limit')))
print('bash commands:', n)
print('flags:', flags)
