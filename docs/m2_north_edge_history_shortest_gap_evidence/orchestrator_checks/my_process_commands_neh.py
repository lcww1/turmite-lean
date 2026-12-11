#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap; the tool is an earlier Lean round's, with its
title, its usage line and one alternative of its pattern changed — notes below on earlier versions of the tool speak
of those rounds; in THIS round the nanoda check has one script folder, nanoda_scripts_final, and the comparison of
compiled module files is started through the session's script run_olean_compare_neh.sh, which the pattern names
as the last alternative): from the session's OWN record, list its Bash
commands since a given stamp that start Lake, Lean, the exporter, nanoda, the accepted verifier, a focused driver or
a script of the nanoda check's script folder (its steps s01 to s08 start Lean, exporter and nanoda processes),
with the record's stamps of the call and of its result and which `nice -n <level>` stands in front of the word
(patched 2026-12-11: the first version of this round looked for `nice -n 19` only and so did not see the session's
`nice -n 10 lake env lean` starts, and it took the end of a call from an unstamped copy of the result record). A
command word is looked for at a command position (the start of the command, or after &&, ;, ||, |, an opening
parenthesis or brace, do or then; environment assignments in front are allowed), after single-quoted and
double-quoted text and here-documents have been blanked out. A record that repeats an earlier call (the session's
record repeats some entries after a context compaction) is counted once. Before the search, the command's own
simple assignments at a command position (NAME=value, the value without blanks or quotes) are substituted for
$NAME and ${NAME}, in order, so that a word given through such a variable is found (the first version of this
tool did not do that and missed two of the session's calls). In this round the script folder of the nanoda check
has two names (nanoda_scripts, nanoda_scripts_final): the pattern takes any name that begins with nanoda_scripts
(the copy of this tool as first run in this round took the first name only and missed the second chain).
Reads only; prints stamps and the matched words.
usage: python3 -I my_process_commands_neh.py <session .jsonl> <ISO start>"""
import json, re, sys
calls, order = {}, []
for line in open(sys.argv[1], encoding='utf-8', errors='replace'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    msg = r.get('message', {})
    cont = msg.get('content') if isinstance(msg, dict) else None
    if not isinstance(cont, list):
        continue
    for c in cont:
        if not isinstance(c, dict):
            continue
        if c.get('type') == 'tool_use' and c.get('name') == 'Bash' and r.get('timestamp', '') >= sys.argv[2] and c['id'] not in calls:
            calls[c['id']] = [r.get('timestamp', ''), c['input'].get('command', ''), bool(c['input'].get('run_in_background')), None]
            order.append(c['id'])
        elif c.get('type') == 'tool_result' and c.get('tool_use_id') in calls and not calls[c['tool_use_id']][3] and r.get('timestamp'):
            calls[c['tool_use_id']][3] = r.get('timestamp', '')
PAT = re.compile(r'(?:^|&&|;|\|\||\||\(|\{|\bdo\b|\bthen\b)\s*(?:[A-Za-z_]+=\S+\s+)*((?:/usr/bin/)?nice -n (\d+) +)?'
                 r'((?:[^\s=]*/)?(?:lake|lean|lean4export|nanoda\w*)(?=\s|$)|(?:sh|zsh|bash) +\S*(?:verify_parity|verify_plateau_\w+)\.sh'
                 r'|python3 -I +\S*nanoda_scripts\w*/\S+|(?:sh|zsh|bash) +\S*run_olean_compare_neh\.sh)')
ASSIGN = re.compile(r'(?:^|&&|;)\s*([A-Za-z_]\w*)=([^\s;&|"\'()]+)(?=\s*(?:&&|;|$))')
def subst(s):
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
    t, cmd, bg, end = calls[i]
    done = []
    hits = [(m.group(2), re.sub(r'^/\S*/toolchains/(\S+)/bin/lean$', r'the pinned lean (toolchain \1)', re.sub(r'^.*/(scripts/|nanoda_scripts\w*/)', r'\1', m.group(3)))) for m in PAT.finditer(subst(blank(cmd)))]
    if hits:
        rows.append((t, end, bg, hits))
print('Bash calls of the session since %s: %d | calls that start such a process: %d' % (sys.argv[2], len(order), len(rows)))
for t, end, bg, hits in rows:
    print('%s -> %s | %s | %s' % (t[11:19], end[11:19] if end else '?', 'background call' if bg else 'foreground call',
                                  ', '.join((('nice -n %s ' % n) if n else 'no nice in front: ') + w for n, w in hits)))
bad = [k for k in range(1, len(rows)) if not rows[k - 1][1] or rows[k][0] < rows[k - 1][1]]
print('background calls among them: %d | listed calls that start before the end of the listed call before them (stamps compared to the millisecond): %d'
      % (sum(1 for r in rows if r[2]), len(bad)))
print('last such call: %s -> %s' % ((rows[-1][0][11:19], rows[-1][1][11:19] if rows[-1][1] else '?') if rows else ('none', '')))
