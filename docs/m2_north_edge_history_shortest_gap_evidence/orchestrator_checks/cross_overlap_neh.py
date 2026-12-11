#!/usr/bin/env python3
"""Orchestrator (neh): were the session's Lean, Lake, exporter, nanoda and comparison processes started and ended
while the subagent was not working? From the session's OWN record this tool takes the session's process-starting
Bash calls (the pattern, the substitution of simple assignments and the blanking of quoted text are those of
my_process_commands_neh.py, copied) with the record's stamp of each call and of its result; for a BACKGROUND call
the end is the stamp of the first later record entry that holds the background task's id together with the word
"completed" (the harness's completion notice). From a COPY of the subagent's record it takes the stamp of every
tool call of the subagent, and from the session's send-stamp files the time of each message to the subagent: the
subagent's working window of a phase runs from the session's message to the subagent's last tool call before the
session's next message. Printed: each window; each process call of the session with the window it would fall in,
if any; the count of calls that intersect a window; the count whose end is unknown. Stamps are compared as text
(ISO, GMT, to the millisecond). Reads only.
usage: python3 -I cross_overlap_neh.py <session .jsonl> <ISO start> <copy of the subagent's record> <send-stamp file> [<send-stamp file> ...]"""
import json, re, sys
if len(sys.argv) < 5:
    sys.exit(__doc__)
rec, start, copy, stamps = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
calls, order, lines = {}, [], []
for line in open(rec, encoding='utf-8', errors='replace'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    ts = r.get('timestamp', '')
    lines.append((ts, line))
    msg = r.get('message', {})
    cont = msg.get('content') if isinstance(msg, dict) else None
    if not isinstance(cont, list):
        continue
    for c in cont:
        if not isinstance(c, dict):
            continue
        if c.get('type') == 'tool_use' and c.get('name') == 'Bash' and ts >= start and c['id'] not in calls:
            calls[c['id']] = [ts, c['input'].get('command', ''), bool(c['input'].get('run_in_background')), None, None]
            order.append(c['id'])
        elif c.get('type') == 'tool_result' and c.get('tool_use_id') in calls and not calls[c['tool_use_id']][3] and ts:
            calls[c['tool_use_id']][3] = ts
            t = c.get('content')
            if isinstance(t, list):
                t = ' '.join(x.get('text', '') for x in t if isinstance(x, dict))
            m = re.search(r'running in background with ID: (\w+)', t or '')
            calls[c['tool_use_id']][4] = m.group(1) if m else None
PAT = re.compile(r'(?:^|&&|;|\|\||\||\(|\{|\bdo\b|\bthen\b)\s*(?:[A-Za-z_]+=\S+\s+)*((?:/usr/bin/)?nice -n (\d+) +)?'
                 r'((?:[^\s=]*/)?(?:lake|lean|lean4export|nanoda\w*)(?=\s|$)|(?:sh|zsh|bash) +\S*(?:verify_parity|verify_plateau_\w+)\.sh'
                 r'|python3 -I +\S*nanoda_scripts\w*/\S+|(?:sh|zsh|bash) +\S*run_olean_compare_neh\.sh)')
ASSIGN = re.compile(r'(?:^|&&|;)\s*([A-Za-z_]\w*)=([^\s;&|"\'()]+)(?=\s*(?:&&|;|$))')
def subst(s):
    done = []
    for m in list(ASSIGN.finditer(s)):
        name, val = m.group(1), m.group(2)
        for k, v in done:
            val = val.replace('${%s}' % k, v)
            val = re.sub(r'\$%s\b' % re.escape(k), lambda _m, v=v: v, val)
        done.append((name, val))
    for k, v in done:
        s = s.replace('${%s}' % k, v)
        s = re.sub(r'\$%s\b' % re.escape(k), lambda _m, v=v: v, s)
    return s
def blank(s):
    s = re.sub(r"<<-?\s*'?(\w+)'?.*?\n\1\b", lambda m: ' ' * len(m.group(0)), s, flags=re.S)
    return re.sub(r"'[^']*'|\"[^\"]*\"", lambda m: ' ' * len(m.group(0)), s)
rows = []
for i in order:
    ts, cmd, bg, end, bid = calls[i]
    if not PAT.search(subst(blank(cmd))):
        continue
    how = 'result of the call'
    if bg:
        end2 = None
        if bid:
            for t2, raw in lines:
                if t2 and end and t2 > end and bid in raw and 'completed' in raw:
                    end2 = t2
                    break
        end, how = end2, 'completion notice of the background task'
    rows.append((ts, end, bg, how))
sends = sorted(open(f, encoding='utf-8').read().strip()[:23] for f in stamps)
tool_ts = []
for line in open(copy, encoding='utf-8', errors='replace'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if r.get('type') != 'assistant':
        continue
    cont = (r.get('message') or {}).get('content') or []
    if any(isinstance(c, dict) and c.get('type') == 'tool_use' for c in cont) and r.get('timestamp'):
        tool_ts.append(r['timestamp'][:23])
windows = []
for k, s in enumerate(sends):
    nxt = sends[k + 1] if k + 1 < len(sends) else '9999'
    inside = [t for t in tool_ts if s <= t < nxt]
    windows.append((s, max(inside) if inside else None, len(inside)))
print('messages of the session to the subagent (send-stamp files): %d | tool calls of the subagent in the copy: %d | of them before the first message: %d'
      % (len(sends), len(tool_ts), sum(1 for t in tool_ts if t < sends[0])))
for k, (s, e, n) in enumerate(windows, 1):
    print('window %d: %s -> %s | tool calls of the subagent in it: %d' % (k, s, e or '(no tool call)', n))
bad = unknown = 0
print('process-starting Bash calls of the session since %s: %d' % (start, len(rows)))
for ts, end, bg, how in rows:
    if not end:
        unknown += 1
    hit = [k for k, (s, e, n) in enumerate(windows, 1) if e and ts[:23] <= e and (end or '9999')[:23] >= s]
    bad += bool(hit)
    print('%s -> %s | %s; end from the %s | intersects a window of the subagent: %s'
          % (ts[:23], (end or '?')[:23], 'background' if bg else 'foreground', how, ('window %s' % hit) if hit else 'no'))
print('calls of the session that intersect a working window of the subagent: %d | calls whose end is unknown: %d' % (bad, unknown))
