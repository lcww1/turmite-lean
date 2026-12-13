#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs; the tool is an earlier Lean round's, with
its title and usage line changed — notes below on earlier versions of the tool speak of that round): from a COPY of the subagent's record, list its Bash
commands that start Lake, Lean, the accepted verifier or a focused driver, with the record's stamp of the call, the
stamp of its end, whether the call was a background call, and whether `nice -n 19` stands in front of the word.
The end of a foreground call is the stamp of its result; the end of a background call is the stamp of the record's
completion notice for the identifier that the call's result names (with the status and exit code the notice gives).
A command word is looked for at a command position (the start of the command, or after &&, ;, ||, |, an opening
parenthesis, do or then; environment assignments in front are allowed), after single-quoted and double-quoted text
has been blanked out, so that a word inside a printf text or a grep pattern is not counted; the number of matches
without that blanking is printed too. A second pass finds a start THROUGH A SHELL VARIABLE: a variable that the
same command assigns a path ending in lake, lean, verify_parity.sh or verify_plateau_*.sh, used at a command
position (optionally after environment assignments, `nice -n 19` and `sh`); the first version of this script did
not have this pass and so missed the one command of the subagent's controls that starts the new driver through a
variable; until the patch of 2026-12-06 14:38:46 GMT this pass also missed a start whose environment assignment is EMPTY
(`EVIDENCE= nice -n 19 sh "${SH}"`, the control C19), so that the command's three starts were counted as two.
Then: whether each listed call starts at or after the end of the one before it, and every OTHER background call of
the record with the first words of its command after the leading cd. A process started inside a script FILE is not
seen here. Reads only; prints stamps, the matched words and, for the other background calls, the first words of the
command.
(patched 2026-12-13 for this round: an opening brace is a command position, and the word `env` may stand before the
assignments; the first run of this round's copy lacked both and listed 4 of the calls.)
usage: python3 -I subagent_process_commands_lvs.py <copy of the record .jsonl>"""
import json, re, sys
calls, order, notices = {}, [], []
for line in open(sys.argv[1], encoding='utf-8', errors='replace'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if r.get('type') == 'attachment':
        s = json.dumps(r, ensure_ascii=False)
        m = re.search(r'<status>([^<]{0,40})</status>', s)
        if m:
            e = re.search(r'exit code (\d+)', s)
            notices.append((r.get('timestamp', ''), s, m.group(1), e.group(1) if e else '?'))
        continue
    msg = r.get('message', {})
    cont = msg.get('content') if isinstance(msg, dict) else None
    if r.get('type') == 'user' and isinstance(cont, str) and '<task-notification>' in cont:
        # the second form of a completion notice (added 2026-12-06 after the first listing of this round found none
        # for the four runs of record): a user-role record whose content is the notice text, delivered while the
        # agent was waiting; the first form is the attachment handled above
        m = re.search(r'<status>([^<]{0,40})</status>', cont)
        if m:
            e = re.search(r'exit code (\d+)', cont)
            notices.append((r.get('timestamp', ''), cont, m.group(1), e.group(1) if e else '?'))
        continue
    if not isinstance(cont, list):
        continue
    for c in cont:
        if not isinstance(c, dict):
            continue
        if c.get('type') == 'tool_use' and c.get('name') == 'Bash' and c['id'] not in calls:
            calls[c['id']] = [r.get('timestamp', ''), c['input'].get('command', ''), bool(c['input'].get('run_in_background')), None, None]
            order.append(c['id'])
        elif c.get('type') == 'tool_result' and c.get('tool_use_id') in calls:
            t = c.get('content')
            if isinstance(t, list):
                t = ' '.join(x.get('text', '') for x in t if isinstance(x, dict))
            calls[c['tool_use_id']][3] = r.get('timestamp', '')
            m = re.search(r'running in background with ID: (\w+)', t or '')
            calls[c['tool_use_id']][4] = m.group(1) if m else None
def end_of(i):
    t, cmd, bg, res, bid = calls[i]
    if not bg:
        return res or '?', ''
    for ts, s, status, code in notices:
        if bid and bid in s and ts >= t:
            return ts, ' (notice: %s, exit code %s)' % (status, code)
    return '?', ' (no completion notice found)'
PAT = re.compile(r'(?:^|&&|;|\|\||\||\(|\{|\bdo\b|\bthen\b)\s*(?:env\s+)?(?:[A-Z_]+=\S+\s+)*(nice -n 19 +)?'
                 r'((?:\S*/)?(?:lake|lean)(?=\s)|sh +\S*(?:verify_parity|verify_plateau_\w+)\.sh)')
HEREDOC = re.compile(r"(<<-?\s*['\"]?(\w+)['\"]?[^\n]*\n)(.*?)(\n\2(?=\n|$))", re.S)
def blank(s):
    # here-document bodies first (added 2026-12-13: a log line written through a here-document is text, not a command),
    # then single-quoted and double-quoted text
    s = HEREDOC.sub(lambda m: m.group(1) + re.sub(r'[^\n]', ' ', m.group(3)) + m.group(4), s)
    return re.sub(r"'[^']*'|\"[^\"]*\"", lambda m: ' ' * len(m.group(0)), s)
VAR = re.compile(r'(?:^|[\s;&(])([A-Za-z_][A-Za-z_0-9]*)=["\']?(\S*?(?:verify_parity\.sh|verify_plateau_\w+\.sh|/lean|/lake))["\']?(?=[\s;&)]|$)')
def through_variable(cmd):
    out = []
    for v, val in {m.group(1): m.group(2) for m in VAR.finditer(cmd)}.items():
        use = re.compile(r'(?:^|&&|;|\|\||\||\(|\{|\bdo\b|\bthen\b)\s*(?:env\s+)?(?:[A-Za-z_]+=(?:"[^"]*"|\'[^\']*\'|\S*)\s+)*'
                         r'(nice -n 19 +)?(?:sh +)?"?\$\{?%s\}?"?(?=\s|$)' % re.escape(v))
        for m in use.finditer(cmd):
            out.append((m.group(1) is not None, re.sub(r'^.*/scripts/', 'scripts/', val) + ' (through the variable %s)' % v))
    return out
rows, raw, listed = [], 0, set()
for i in order:
    t, cmd, bg, res, bid = calls[i]
    raw += len(PAT.findall(cmd))
    hits = [(m.group(1) is not None, re.sub(r'^.*/scripts/', 'scripts/', m.group(2))) for m in PAT.finditer(blank(cmd))]
    hits += through_variable(cmd)
    if hits:
        end, note = end_of(i)
        rows.append((t, end, bg, hits, note)); listed.add(i)
print('Bash calls in the record: %d | calls that start lake, lean, the verifier or a focused driver: %d | starts in them: %d | of them with nice -n 19 in front: %d'
      % (len(order), len(rows), sum(len(r[3]) for r in rows), sum(1 for r in rows for x in r[3] if x[0])))
print('of the starts: by a command word %d, through a shell variable %d' % (
    sum(1 for r in rows for x in r[3] if 'through the variable' not in x[1]), sum(1 for r in rows for x in r[3] if 'through the variable' in x[1])))
print('of the listed calls: foreground %d, background %d' % (sum(1 for r in rows if not r[2]), sum(1 for r in rows if r[2])))
print('matches of the command-word pattern without blanking the quoted text: %d' % raw)
for t, end, bg, hits, note in rows:
    print('%s -> %s | %s | %s%s' % (t[11:19], end[11:19] if end != '?' else '?', 'background call' if bg else 'foreground call',
                                    ', '.join(('nice -n 19 ' if n else 'NO NICE: ') + w for n, w in hits), note))
bad = [(rows[k - 1], rows[k]) for k in range(1, len(rows)) if rows[k - 1][1] == '?' or rows[k][0] < rows[k - 1][1]]
print('listed calls that start before the end of the listed call before them (stamps compared to the millisecond): %d' % len(bad))
for a, b in bad:
    print('   %s starts before %s ends (%s)' % (b[0][11:23], a[0][11:19], a[1][11:23]))
others = [i for i in order if calls[i][2] and i not in listed]
print('other background calls of the record: %d' % len(others))
for i in others:
    t, cmd, bg, res, bid = calls[i]
    end, note = end_of(i)
    words = re.sub(r'^cd \S+ && ', '', cmd).replace('/private/tmp/claude-501/s/287161708042/scratchpad', 'SP').split()
    over = [r for r in rows if r[0] < end and t < r[1]]
    print('%s -> %s | %s%s | overlaps a listed call: %s' % (t[11:19], end[11:19] if end != '?' else '?', ' '.join(words[:4])[:110], note, 'yes' if over else 'no'))
