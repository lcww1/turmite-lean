#!/usr/bin/env python3
"""Orchestrator: the command lines, as submitted, of the subagent's ten commands of record (the accepted verifier,
the seven inherited focused drivers, the new focused driver, the repository build), taken from a COPY of the subagent's record. A command is selected when
it writes a start file `record_<tag>_start.txt` and holds `nice -n 19`. The session's scratch directory is written
<scratch> and the repository <repository>; nothing else is changed. The stamp is the record's stamp of the call (the
submission), which lies before the `date -u` that the command itself writes into its start file.

usage: python3 -I runs_of_record_commands_lvs.py <copy of the subagent's record (.jsonl)> <scratch directory> <repository>"""
import json
import re
import sys

if len(sys.argv) != 4:
    sys.exit(__doc__)
copy, scratch, repo = sys.argv[1], sys.argv[2].rstrip('/'), sys.argv[3].rstrip('/')
START = re.compile(r'record_([a-z0-9]+)_start\.txt')
seen, rows = set(), []
for line in open(copy, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line:
        continue
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if not isinstance(r, dict):
        continue
    for c in (r.get('message') or {}).get('content') or []:
        if not (isinstance(c, dict) and c.get('type') == 'tool_use' and c.get('name') == 'Bash'):
            continue
        if c.get('id') in seen:
            continue
        seen.add(c.get('id'))
        inp = c.get('input') or {}
        cmd = inp.get('command') or ''
        m = START.search(cmd)
        if m and 'nice -n 19' in cmd and '> ' + scratch in cmd:
            rows.append((r.get('timestamp') or '', m.group(1), bool(inp.get('run_in_background')), cmd))
print('The subagent\'s runs of record: each command line as submitted (one Bash call each), from the session\'s copy')
print('of the subagent\'s record. <scratch> = the session\'s scratch directory, <repository> = the repository.')
print('commands found: %d' % len(rows))
for ts, tag, bg, cmd in rows:
    shown = cmd.replace(scratch, '<scratch>').replace(repo, '<repository>')
    assert '/Users/' not in shown and '/private/' not in shown, 'a path outside the two named trees is left'
    assert not re.search(r'\ba[0-9a-f]{16}\b', shown), 'an identifier-shaped token is left'
    print()
    print('%s GMT | run "%s" | %s call | %d lines, %d characters as submitted' % (
        ts[:19].replace('T', ' '), tag, 'background' if bg else 'foreground', cmd.count('\n') + 1, len(cmd)))
    print(shown)
