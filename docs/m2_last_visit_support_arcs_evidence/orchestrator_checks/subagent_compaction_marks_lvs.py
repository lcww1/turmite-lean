#!/usr/bin/env python3
"""Orchestrator (lvs, the north-edge history criterion at the shortest strict gap): the compaction marks in a copy of the subagent's
record, set beside the stamps of its hand-back calls and of the session's messages as that record holds them.
Reads the copy only; prints stamps, entry kinds, tool names and lengths, never a text of the record.

For every entry: its stamp and type. Listed are (a) entries whose subtype is compact_boundary, (b) entries flagged
as a compaction summary (length only), (c) the subagent's hand-back calls, (d) entries of type user whose content
is a plain string and that are not such a summary: these are the messages that start or resume the agent (length
only), (e) for each mark, the last tool call before it and the first tool call after it. Entries that carry no
stamp are not listed and their tool calls are not counted; their number is printed.

usage: python3 -I subagent_compaction_marks_lvs.py <copy of the record> [<copy> ...]"""
import json, sys

for path in sys.argv[1:]:
    rows = []          # (stamp, label)
    calls = []         # (stamp, tool name)
    n = 0
    nostamp = 0
    for line in open(path, encoding='utf-8', errors='replace'):
        n += 1
        try:
            d = json.loads(line)
        except Exception:
            continue
        ts = d.get('timestamp') or ''
        c = (d.get('message') or {}).get('content')
        if not ts:
            nostamp += 1
            continue
        if d.get('subtype') == 'compact_boundary':
            rows.append((ts, 'COMPACTION MARK (type %s, subtype compact_boundary)' % d.get('type')))
        elif d.get('isCompactSummary'):
            rows.append((ts, 'compaction summary (type %s, %d characters)' % (d.get('type'), len(c) if isinstance(c, str) else -1)))
        elif d.get('type') == 'user' and isinstance(c, str):
            rows.append((ts, 'message to the agent (type user, a plain string of %d characters)' % len(c)))
        if isinstance(c, list):
            for x in c:
                if isinstance(x, dict) and x.get('type') == 'tool_use':
                    calls.append((ts, str(x.get('name'))))
                    if x.get('name') == 'SubagentHandback':
                        rows.append((ts, 'HAND-BACK call of the subagent'))
    marks = [ts for ts, lab in rows if lab.startswith('COMPACTION MARK')]
    print('===== %s: %d record lines, %d of them without a stamp | compaction marks: %d | hand-back calls: %d | tool calls: %d' % (
        path.split('/')[-1], n, nostamp, len(marks), sum(1 for _, lab in rows if lab.startswith('HAND-BACK')), len(calls)))
    for ts, lab in sorted(rows):
        print('   %s  %s' % (ts, lab))
    for m in marks:
        before = [c for c in calls if c[0] < m]
        after = [c for c in calls if c[0] > m]
        print('   mark %s: last tool call before it %s | first tool call after it %s' % (
            m, '%s (%s)' % before[-1] if before else 'none', '%s (%s)' % after[0] if after else 'none'))
