#!/usr/bin/env python3
"""Orchestrator (lvs): two listings from the session's OWN record since a given stamp, as sources for two sentences
of its texts. (1) CLOSED MODULES: every tool call of the session whose input names one of the six closed modules
(a name beginning BlankReplay, or ReplayTraversal): Read calls (there should be none) and Bash commands, each with
its stamp, the closed names it holds and the text around the first of them (shortened). The listing shows the
submitted input only; whether a command displayed bytes of such a file is for the reader to judge from the text.
(2) WRITES: every Write, Edit or NotebookEdit call of the session with a path inside the repository (there should
be none: the session writes to the repository only through its placement scripts, run by Bash), and the stamps of
(the scratch root is written SP, the repository REPO and a folder of the harness that is named after the session's
working folder, with the session's id if it follows, SESSION-RECORD-DIR)
the session's Bash commands that name the new module directory or the new driver directory together with a word
or sign that can write (cp, mv, tee, install, rsync, ditto, a redirection sign, sed -i, touch, rm, chmod, git add,
git mv, git rm, git apply, git checkout, git restore), with the text around the directory name. A record that
repeats an earlier call is counted once. Reads only.
usage: python3 -I my_closed_modules_and_writes_lvs.py <session .jsonl> <ISO start>"""
import json, re, sys
if len(sys.argv) != 3:
    sys.exit(__doc__)
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
CLOSED = re.compile(r'BlankReplay\w*|ReplayTraversal')
NEWDIR = re.compile(r'TurmiteLean/Highways/PlateauLastVisitSupportArcs|scripts/plateau_last_visit_support_arcs')
WRITER = re.compile(r'(?:^|[\s;&|(])(?:cp|mv|tee|install|rsync|ditto|touch|rm|chmod)\s|sed\s+-i|>>?|git\s+(?:-C\s+\S+\s+)?(?:add|mv|rm|apply|checkout|restore)\b')
RECDIR = re.compile(r'(?:/[\w.\-]+)*/-Users-[\w.\-]+(?:/[0-9a-f]{8}-[0-9a-f\-]{27})?')
def short(s):
    return re.sub(r'\s+', ' ', RECDIR.sub('SESSION-RECORD-DIR', s.replace(SP, 'SP').replace(REPO, 'REPO')))
seen = set(); nbash = 0
closed_read, closed_bash, repo_edits, dir_writes, dir_mentions = [], [], [], [], 0
for line in open(sys.argv[1], encoding='utf-8', errors='replace'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    ts = r.get('timestamp', '')
    cont = (r.get('message') or {}).get('content') if isinstance(r.get('message'), dict) else None
    if not isinstance(cont, list) or ts < sys.argv[2]:
        continue
    for c in cont:
        if not (isinstance(c, dict) and c.get('type') == 'tool_use') or c.get('id') in seen:
            continue
        seen.add(c.get('id'))
        name, inp = c.get('name'), c.get('input') or {}
        if name == 'Read' and CLOSED.search(inp.get('file_path', '')):
            closed_read.append((ts, inp.get('file_path', '')))
        if name in ('Write', 'Edit', 'NotebookEdit') and (inp.get('file_path', '') or inp.get('notebook_path', '')).startswith(REPO + '/'):
            repo_edits.append((ts, inp.get('file_path', '')))
        if name == 'Bash':
            nbash += 1
            cmd = short(inp.get('command', ''))
            m = CLOSED.search(cmd)
            if m:
                closed_bash.append((ts, sorted(set(CLOSED.findall(cmd))), cmd[max(0, m.start() - 110):m.end() + 70]))
            m = NEWDIR.search(cmd)
            if m:
                dir_mentions += 1
                if WRITER.search(cmd):
                    dir_writes.append((ts, cmd[max(0, m.start() - 130):m.end() + 60]))
print('since %s: Bash calls of the session: %d' % (sys.argv[2], nbash))
print('(1) CLOSED MODULES. Read calls naming a closed module: %d | Bash commands naming one: %d' % (len(closed_read), len(closed_bash)))
for ts, p in closed_read:
    print('   Read %s | %s' % (ts[:19], short(p)))
for ts, names, ctx in closed_bash:
    print('   %s | %s | ... %s ...' % (ts[:19], ', '.join(names), ctx))
print('(2) WRITES. Write, Edit or NotebookEdit calls with a path inside the repository: %d' % len(repo_edits))
for ts, p in repo_edits:
    print('   %s | %s' % (ts[:19], short(p)))
print('    Bash commands naming the new module directory or the new driver directory: %d | of them holding a word or sign that can write: %d'
      % (dir_mentions, len(dir_writes)))
for ts, ctx in dir_writes:
    print('   %s | ... %s ...' % (ts[:19], ctx))
