#!/usr/bin/env python3
"""Orchestrator (fcv): write ONE Bash call of the session, as its own record holds it, to two files: the command as
submitted (with the call's stamp and one-line description in a head line) and the result text as the harness returned
it. For checks that the session ran as a command typed into the call (no script file) and whose output was only
displayed: the two files are then the evidence of what ran and what it printed. Reads the session's record; refuses
to overwrite; refuses if not exactly one Bash call has a stamp that starts with the given prefix.
usage: python3 -I extract_my_call_fcv.py <session .jsonl> <ISO stamp prefix, e.g. 2026-12-09T17:13:54> <out: command file> <out: result file>"""
import json, os, sys
if len(sys.argv) != 5:
    sys.exit(__doc__)
path, prefix, outc, outr = sys.argv[1:]
for o in (outc, outr):
    if os.path.exists(o):
        sys.exit('refusing to overwrite ' + o)
calls, results = {}, {}
for line in open(path, encoding='utf-8'):
    if prefix[:13] not in line and 'tool_result' not in line:
        continue
    try:
        r = json.loads(line)
    except Exception:
        continue
    ts = r.get('timestamp') or ''
    m = r.get('message') or {}
    if not isinstance(m.get('content'), list):
        continue
    for c in m['content']:
        if not isinstance(c, dict):
            continue
        if c.get('type') == 'tool_use' and c.get('name') == 'Bash' and ts.startswith(prefix):
            calls[c['id']] = (ts, c['input'].get('description', ''), c['input'].get('command', ''))
        if c.get('type') == 'tool_result' and c.get('tool_use_id') in calls and c['tool_use_id'] not in results:
            b = c.get('content')
            if isinstance(b, list):
                b = '\n'.join(x.get('text', '') for x in b if isinstance(x, dict))
            results[c['tool_use_id']] = (ts, b or '')
if len(calls) != 1:
    sys.exit('Bash calls with that stamp prefix: %d (need exactly 1)' % len(calls))
k = next(iter(calls))
if k not in results:
    sys.exit('no result found for the call')
ts, d, cmd = calls[k]
with open(outc, 'x', encoding='utf-8') as g:
    g.write('# the session\'s Bash call stamped %s; its one-line description: %s\n# the command as submitted follows\n' % (ts, d))
    g.write(cmd + ('' if cmd.endswith('\n') else '\n'))
with open(outr, 'x', encoding='utf-8') as g:
    g.write(results[k][1] + ('' if results[k][1].endswith('\n') else '\n'))
print('call %s | command %d characters | result stamped %s, %d lines' % (ts, len(cmd), results[k][0], results[k][1].count('\n') + 1))
