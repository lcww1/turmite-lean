#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): in a cp -L copy of the subagent's
record, the submitted Bash commands since a stamp in which (a) lean or lake is a command word, (b) a shell starts a
script whose name contains verify_plateau_slide_failure or verify_parity (sh -n syntax checks listed apart). The
bodies of here-documents are not searched. Every match is printed with its context so that it can be looked at.
usage: python3 -I subagent_tool_starts_nsc.py <copy> <ISO start>"""
import json, re, sys
copy, start = sys.argv[1:3]
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
short = lambda s: re.sub(r'\s+', ' ', s.replace(SP, 'SP').replace(REPO, 'REPO'))
def strip(c): return re.sub(r"<<-?\s*'?(\w+)'?.*?\n\1\b", ' ', c, flags=re.S)
KINDS = [('lean or lake as a command word', r'(?:^|[;&|(]\s*|nice -n \d+ |env |exec )(?:\S*/bin/)?(?:lake|lean)\s'),
         ('a shell starts the focused driver or a copy of it', r'(?:^|[;&|(]\s*|nice -n \d+ |env |exec )(?:sh|zsh|bash)\s+(?!-n\s)(?:-\S+\s+)*\S*verify_plateau_slide_failure\S*'),
         ('a shell starts the full verifier or a copy of it', r'(?:^|[;&|(]\s*|nice -n \d+ |env |exec )(?:sh|zsh|bash)\s+(?!-n\s)(?:-\S+\s+)*\S*verify_parity\S*'),
         ('sh -n syntax check of either script', r'(?:^|[;&|(]\s*)(?:sh|zsh|bash)\s+-n\s+\S*verify_(?:plateau_slide_failure|parity)\S*')]
seen, cmds = set(), []
for line in open(copy, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    c = (r.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    w = r.get('wireToolInputs') or {}
    for b in c:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash' and b['id'] not in seen:
            seen.add(b['id']); cmds.append((ts, (w.get(b['id']) or b.get('input') or {}).get('command', '')))
print('Bash commands since %s: %d' % (start, len(cmds)))
for name, pat in KINDS:
    hits = [(ts, m, s) for ts, cmd in cmds for s in [strip(cmd)] for m in re.finditer(pat, s)]
    print('== %s: %d match(es) in %d command(s)' % (name, len(hits), len(set(ts for ts, _, _ in hits))))
    for ts, m, s in hits: print('   %s ...%s...' % (ts[11:19], short(s[max(0, m.start() - 90):m.end() + 150])))
