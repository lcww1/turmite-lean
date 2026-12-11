#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): a supplement to
my_inherited_displays_neh.py, which sees a line range only when a `sed -n` or `awk 'NR>=a && NR<=b'` is followed
directly by a library path in one of a few spellings. This tool lists, from the session's OWN record, EVERY Bash
command since <ISO start> whose text outside here-documents holds a `sed -n '...'` or an `awk ... '...'` whose
file argument can be a Lean file of the library: an argument that holds `TurmiteLean`, or ends in `.lean`, or is a
shell variable or positional parameter (alone or followed by a path that does not end in a text suffix). For each
command it prints the time of the call and every such fragment (the program, its quoted script and its first
argument), and the lines of the command that assign a variable a path with `TurmiteLean` or the list of library
files, or that assign a variable used alone as such an argument. Arguments under the milestone's new directory are
marked NEW, arguments under the session's own review folder (`$R/` or its path) SCRATCH. An argument that is a bare
variable is resolved through its assignments in the same command (changed 2026-12-11; the form before listed it
unmarked): NEW if a value lies under the new directory, TEXT if every value found ends in a text suffix or lies
under the session's scratch folders (a text file such as the audit or a draft, not a Lean file of the library);
with no assignment in the command, or a value that can be a library file, it stays unmarked. The unmarked
fragments are the ones whose file can be an inherited Lean file of the library. The tool counts no displayed
lines. Limits: a display by a script file, by `head`, `tail`, `cat` or `grep` is not listed here.
usage: python3 -I my_inherited_displays_supplement_neh.py <session .jsonl> <ISO start>"""
import json, re, sys
if len(sys.argv) != 3:
    sys.exit(__doc__)
path, start = sys.argv[1:]
NEW = 'PlateauNorthEdgeHistory'
SPS = '/private/tmp/claude-501/s/287161708042/scratchpad'
FRAG = re.compile(r"""\b(sed -n|awk(?: -v \S+)*) +('[^']*'|"[^"]*") +(\S+)""")
TEXT = re.compile(r'\.(txt|md|py|sh|json|jsonl|tsv|tmpl|sha256|out|log)["\']?$')
ASSIGN = re.compile(r'\b[A-Za-z_][A-Za-z0-9_]*=\S*(?:TurmiteLean|lean_files_no_replay)\S*')
def short(s):
    return s.replace(SPS, 'SP').replace('/Users/liamwelsh/Claude/turmite-lean', 'REPO')
def candidate(arg):
    a = arg.strip('"\';')
    if 'TurmiteLean' in a or a.endswith('.lean'):
        return True
    if a.startswith('$') and not TEXT.search(a):
        return True
    return False
seen = set(); n = 0; cmds = 0; frags = 0; newfr = 0; scr = 0; txt = 0; cmds_other = 0
for line in open(path, encoding='utf-8'):
    if 'tool_use' not in line:
        continue
    try:
        r = json.loads(line)
    except Exception:
        continue
    ts = r.get('timestamp') or ''
    if r.get('type') != 'assistant' or ts < start:
        continue
    for c in (r.get('message') or {}).get('content') or []:
        if not isinstance(c, dict) or c.get('type') != 'tool_use' or c.get('name') != 'Bash' or c.get('id') in seen:
            continue
        seen.add(c.get('id')); n += 1
        cmd = (c.get('input') or {}).get('command') or ''
        body = re.sub(r"<<'?EOF'?.*?^EOF$", '', cmd, flags=re.S | re.M)
        if 'TurmiteLean' not in body and 'lean_files_no_replay' not in body and '.lean' not in body:
            continue
        fr = [m for m in FRAG.finditer(body) if candidate(m.group(3))]
        if not fr:
            continue
        cmds += 1
        print('%s  %s' % (ts[:19], ((c.get('input') or {}).get('description') or '')[:140]))
        asg = set(short(m.group(0))[:200] for m in ASSIGN.finditer(body))
        for m in fr:
            v = re.fullmatch(r'"?\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?"?;?', m.group(3))
            if v:
                for mm in re.finditer(r'\b%s=\S+' % re.escape(v.group(1)), body):
                    asg.add(short(mm.group(0))[:200])
        for a in sorted(asg):
            print('      assigns: ' + a)
        other = 0
        for m in fr:
            frags += 1
            arg = m.group(3)
            new = NEW in arg
            scratch = (not new) and (arg.lstrip('"').startswith('$R/') or arg.lstrip('"').startswith(SPS + '/review_neh'))
            text = False
            v = re.fullmatch(r'"?\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?"?;?', arg)
            if v and not new and not scratch:
                vals = [mm.group(1).strip('"\';') for mm in re.finditer(r'\b%s=(\S+)' % re.escape(v.group(1)), body)]
                if any(NEW in x for x in vals):
                    new = True
                elif vals and all(TEXT.search(x) or x.startswith('$R/') or x.startswith('$SP/') or x.startswith(SPS) for x in vals):
                    text = True
            newfr += new; scr += scratch; txt += text; other += (not new and not scratch and not text)
            print('      %s%s %s %s' % ('NEW  ' if new else 'SCRATCH  ' if scratch else 'TEXT  ' if text else '', m.group(1), m.group(2)[:120], short(arg)[:150]))
        cmds_other += (other > 0)
print('Bash calls of the session since %s: %d | commands listed: %d | fragments in them: %d | of the fragments: NEW %d, SCRATCH %d, TEXT %d, unmarked %d | commands with at least one unmarked fragment: %d' % (start, n, cmds, frags, newfr, scr, txt, frags - newfr - scr - txt, cmds_other))
