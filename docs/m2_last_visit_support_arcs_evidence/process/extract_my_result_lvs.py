#!/usr/bin/env python3
"""Orchestrator (lvs): write the displayed result of ONE Bash call of the session's own to a file, taken from the
session's own record by the call's stamp (read-only on the record). The file starts with three header lines: what it
is, the call's stamp and description, the result's stamp. The command's text is not written.
usage: python3 -I extract_my_result_lvs.py <session .jsonl> <ISO stamp of the call, to the millisecond> <out (must not exist)>"""
import json, os, sys
me, stamp, out = sys.argv[1:4]
assert not os.path.exists(out)
uses = {}; hit = []
for line in open(me, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    c = (r.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    for b in c:
        if not isinstance(b, dict): continue
        if b.get('type') == 'tool_use' and b.get('name') == 'Bash' and (r.get('timestamp') or '') == stamp:
            uses[b['id']] = (b.get('input') or {}).get('description') or ''
        if b.get('type') == 'tool_result' and b.get('tool_use_id') in uses:
            t = b.get('content')
            if isinstance(t, list): t = '\n'.join(x.get('text', '') for x in t if isinstance(x, dict))
            hit.append((uses[b['tool_use_id']], r.get('timestamp') or '', t or ''))
assert len(hit) == 1, len(hit)
d, ts, t = hit[0]
open(out, 'w', encoding='utf-8').write(
    "The displayed result of one command of the orchestrating session, copied by script from the session's own record.\n"
    'Call stamped %s; its description: %s\nResult stamped %s. The result follows, unchanged.\n\n%s\n' % (stamp, d, ts, t.rstrip('\n')))
print('written: %d lines' % (t.count('\n') + 5))
