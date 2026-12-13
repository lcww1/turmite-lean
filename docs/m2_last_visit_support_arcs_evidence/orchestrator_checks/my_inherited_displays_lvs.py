#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): list, from the session's OWN record, its tool calls since <ISO start> that display lines of an
INHERITED Lean file of the library (a path under TurmiteLean/ other than the two new modules of this milestone):
(a) Read calls on such a file (with offset and limit, if given); (b) Bash commands that hold `sed -n '<a>,<b>p'`
followed by such a path, or `awk 'NR>=<a> && NR<=<b> ...'` followed by such a path (each range is printed with its
file; added 2026-12-09 after the first run, which saw the sed form only); (c) the number of Bash commands that name
such a path in another way (a grep, a script argument, a digest), listed with the call's own one-line description
only.
The tool classifies nothing: whether a displayed range holds a statement or proof text is said in the README from
the session's reading of this list. Limits: a display made by a script that takes the path from a list file, or by
a command that builds the path from a shell variable other than $R, $REPO or $Q, is not seen in (a) or (b). A listed
range was not necessarily displayed: the command may have sent it to a file or to another command (changed
2026-12-10: the variable $Q, single lines and several ranges in one `sed` are seen too; the first form saw one range
with $R or $REPO only).
usage: python3 -I my_inherited_displays_lvs.py <session .jsonl> <ISO start>"""
import json, re, sys
if len(sys.argv) != 3:
    sys.exit(__doc__)
path, start = sys.argv[1:]
NEW = 'TurmiteLean/Highways/PlateauLastVisitSupportArcs/'
PAT = re.compile(r"sed -n '?((?:\d+(?:,\d+)?p;?)+)'? +(?:\"?\$(?:R|REPO|Q|\{R\}|\{REPO\}|\{Q\})\"?/|/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/)?(TurmiteLean/[A-Za-z0-9_./]+\.lean)")
AWK = re.compile(r"awk 'NR>=(\d+) && NR<=(\d+)[^']*' +(?:\"?\$(?:R|REPO|Q|\{R\}|\{REPO\}|\{Q\})\"?/|/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/)?(TurmiteLean/[A-Za-z0-9_./]+\.lean)")
ANY = re.compile(r'TurmiteLean/[A-Za-z0-9_./]+\.lean')
seen = set(); reads = []; seds = []; other = []; ncalls = 0
for line in open(path, encoding='utf-8'):
    if 'tool_use' not in line:
        continue
    try:
        r = json.loads(line)
    except Exception:
        continue
    ts = r.get('timestamp') or ''
    if not ts or ts < start:
        continue
    m = r.get('message') or {}
    if not isinstance(m.get('content'), list):
        continue
    for c in m['content']:
        if not isinstance(c, dict) or c.get('type') != 'tool_use' or c.get('id') in seen:
            continue
        seen.add(c['id']); ncalls += 1
        i = c.get('input') or {}
        if c.get('name') == 'Read':
            fp = i.get('file_path', '')
            k = fp.find('TurmiteLean/')
            if '/turmite-lean/TurmiteLean/' in fp and NEW not in fp:
                reads.append((ts, fp[k:], i.get('offset'), i.get('limit')))
        elif c.get('name') == 'Bash':
            cmd = i.get('command', '')
            sedhits = [(a, b or a, f) for spec, f in PAT.findall(cmd) for a, b in re.findall(r'(\d+)(?:,(\d+))?p', spec)]
            hits = [(a, b, f) for a, b, f in sedhits + AWK.findall(cmd) if NEW not in f]
            for a, b, f in hits:
                seds.append((ts, f, int(a), int(b)))
            if not hits and any(NEW not in f for f in ANY.findall(cmd)) and '<<' not in cmd.split('TurmiteLean/')[0][-400:]:
                other.append((ts, i.get('description', '')))
print("the session's tool calls since %s: %d" % (start, ncalls))
print('(a) Read calls on an inherited Lean file of the library: %d' % len(reads))
for ts, f, o, l in reads:
    print('   %s  %s  offset %s limit %s' % (ts[11:19], f, o, l))
print("(b) `sed -n` or `awk` line ranges of an inherited Lean file of the library: %d ranges, %d lines in all" % (len(seds), sum(b - a + 1 for _, _, a, b in seds)))
for ts, f, a, b in seds:
    print('   %s  %s  lines %d to %d' % (ts[11:19], f, a, b))
print('(c) other Bash commands that name such a file outside a here-document head: %d' % len(other))
for ts, d in other:
    print('   %s  %s' % (ts[11:19], d[:150]))
