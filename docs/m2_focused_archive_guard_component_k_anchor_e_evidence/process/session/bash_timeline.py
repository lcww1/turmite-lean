#!/usr/bin/env python3
"""Orchestrator: time line of the subagent's submitted Bash commands (stamp, background flag, shortened head) and
of the harness's task notices (attachment records of the type queued_command) and compaction records in a cp -L copy
of its record (read-only).
usage: python3 -I bash_timeline.py <copy .jsonl> <ISO start> [head chars]"""
import json, re, sys
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
start = sys.argv[2]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 150
rows = []
for line in open(sys.argv[1], encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    t = ts[11:19]
    msg = r.get('message') or {}
    content = msg.get('content')
    if r.get('type') == 'assistant' and isinstance(content, list):
        for c in content:
            if isinstance(c, dict) and c.get('type') == 'tool_use':
                i = c.get('input') or {}
                if c.get('name') == 'Bash':
                    cmd = i.get('command', '').replace(SP, 'SP').replace('/Users/liamwelsh/Claude/turmite-lean', 'REPO')
                    cmd = re.sub(r'^cd REPO && ', '', cmd)
                    rows.append((ts, t, 'BASH%s' % (' [background]' if i.get('run_in_background') else ''), cmd.replace('\n', ' ')[:n]))
                else:
                    rows.append((ts, t, c.get('name'), (i.get('file_path') or '').replace(SP, 'SP')[-70:]))
    elif r.get('type') == 'attachment':
        a = r.get('attachment') or {}
        if a.get('type') == 'queued_command':
            prompt = a.get('prompt') if isinstance(a.get('prompt'), str) else json.dumps(a.get('prompt'))
            if 'task-notification' in (prompt or ''):
                m = re.search(r'<status>([^<]*)</status>', prompt); k = re.search(r'<task-id>([^<]*)</task-id>', prompt)
                own = str(a.get('timestamp') or '')
                rows.append((ts, t, 'NOTICE', 'task %s %s | the notice\'s own stamp %s' % (k.group(1) if k else '?', m.group(1) if m else '?', own[11:19] if len(own) > 19 else own)))
    else:
        text = content if isinstance(content, str) else ' '.join(
            (c.get('text') or (c.get('content') if isinstance(c.get('content'), str) else '') or '') for c in (content or []) if isinstance(c, dict))
        if '<task-notification>' in text:
            m = re.search(r'<status>([^<]*)</status>', text); s = re.search(r'<summary>([^<]*)</summary>', text)
            rows.append((ts, t, 'NOTICE', '%s | %s' % (m.group(1) if m else '?', (s.group(1) if s else '')[:n])))
        if r.get('isCompactSummary') or r.get('subtype') == 'compact_boundary':
            rows.append((ts, t, 'COMPACTION', str(r.get('subtype') or 'summary')))
only = '--bash' in sys.argv
for ts, t, kind, text in sorted(rows):
    if only and not (kind.startswith('BASH') or kind in ('NOTICE', 'COMPACTION')): continue
    print(t, kind, '|', text)
