#!/usr/bin/env python3
"""Orchestrator (lvs): from a copy of the subagent's record, list its Read calls on library files under
TurmiteLean/ other than the two new modules: per file the number of calls, how many name no line range (a whole
file) and the ranges named; and count its Bash commands that name such a file, by the display or search word used.
Submitted tool inputs only; what a call displayed is not examined. Reads the copy; writes nothing.
usage: python3 -I subagent_inherited_reads_lvs.py <copy of the record .jsonl>"""
import json, re, sys
if len(sys.argv) != 2:
    sys.exit(__doc__)
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
NEW = 'TurmiteLean/Highways/PlateauLastVisitSupportArcs/'
reads = {}
bash = {}
nb = 0
for line in open(sys.argv[1], encoding='utf-8'):
    try:
        r = json.loads(line)
    except Exception:
        continue
    c = (r.get('message') or {}).get('content')
    if r.get('type') != 'assistant' or not isinstance(c, list):
        continue
    for b in c:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use'):
            continue
        i = b.get('input') or {}
        if b.get('name') == 'Read':
            p = i.get('file_path', '')
            if p.startswith(REPO + 'TurmiteLean/') and not p.startswith(REPO + NEW):
                reads.setdefault(p[len(REPO):], []).append((i.get('offset'), i.get('limit')))
        elif b.get('name') == 'Bash':
            cmd = i.get('command', '')
            body = re.sub(r"<<'?(\w+)'?.*?\n\1\n", ' <heredoc> ', cmd, flags=re.S)
            hits = set(h for h in re.findall(re.escape(REPO) + r'(TurmiteLean/[\w./\-]+\.lean)', body) if not h.startswith(NEW))
            if hits:
                nb += 1
                for w in set(re.findall(r'(?:^|[;&|(]\s*|\s)(?:/usr/bin/|/bin/)?(sed|awk|cat|head|tail|grep|cmp|diff|shasum|wc|cp)\b', body)):
                    bash[w] = bash.get(w, 0) + 1
calls = sum(len(v) for v in reads.values())
whole = sum(1 for v in reads.values() for (o, l) in v if o is None and l is None)
print('Read calls on inherited library files: %d | distinct files: %d | calls without a line range: %d | files with such a call: %d' % (
    calls, len(reads), whole, sum(1 for v in reads.values() if any(o is None and l is None for o, l in v))))
for p in sorted(reads):
    v = reads[p]
    print('   %-72s calls %d | %s' % (p, len(v), ', '.join('whole' if (o is None and l is None) else '%s+%s' % (o, l) for o, l in v)))
print('Bash commands naming an inherited library file: %d | by word (a command may hold several): %s' % (nb, dict(sorted(bash.items()))))
