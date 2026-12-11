#!/usr/bin/env python3
"""Orchestrator (neh): from a COPY of the subagent's record, print the full text of every Bash command that the
subagent submitted and that starts Lake, Lean, the accepted verifier or a focused driver at a command position
(the pattern and the blanking of quoted text are those of the listing subagent_process_commands_neh.py, so the
commands printed here are the calls that that listing counts), with the record's stamp of the call. The scratch root is written SP and the repository REPO; a token shaped like an agent id is
masked. Submitted tool inputs only; what a command printed is not examined. Reads the copy; writes nothing.
usage: python3 -I subagent_process_command_lines_neh.py <copy of the record .jsonl>"""
import json, re, sys
if len(sys.argv) != 2:
    sys.exit(__doc__)
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
PAT = re.compile(r'(?:^|&&|;|\|\||\||\(|\bdo\b|\bthen\b)\s*(?:[A-Z_]+=\S+\s+)*(nice -n 19 +)?'
                 r'((?:\S*/)?(?:lake|lean)(?=\s)|sh +\S*(?:verify_parity|verify_plateau_\w+)\.sh)')
blank = lambda s: re.sub(r"'[^']*'|\"[^\"]*\"", lambda m: ' ' * len(m.group(0)), s)
n = 0; starts = 0; seen = set()
out = []
for line in open(sys.argv[1], encoding='utf-8'):
    try:
        r = json.loads(line)
    except Exception:
        continue
    if r.get('type') != 'assistant':
        continue
    for b in (r.get('message') or {}).get('content') or []:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash') or b.get('id') in seen:
            continue
        seen.add(b.get('id'))
        cmd = (b.get('input') or {}).get('command', '')
        k = len(PAT.findall(blank(cmd)))
        if not k:
            continue
        n += 1; starts += k
        t = cmd.replace(SP, 'SP').replace(REPO, 'REPO')
        t = re.sub(r'\ba[0-9a-f]{16}\b', '<id>', t)
        bg = ' | background call' if (b.get('input') or {}).get('run_in_background') else ''
        out.append('----- %s%s | starts in the command: %d\n%s' % ((r.get('timestamp') or '')[:19], bg, k, t))
print('Bash commands of the record that start such a process: %d | starts in them: %d' % (n, starts))
print('\n'.join(out))
