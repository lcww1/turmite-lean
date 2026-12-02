#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): what the session's OWN Bash commands of this
milestone were, read from the session's own record (submitted tool inputs and their results; read-only).
Part 1 counts, since the commission's stamp: the commands in which lean or lake is a command word; those that start
the accepted verifier's script directly; those that start the focused shell driver directly; those that start the
session's own sample of the guard (which runs a candidate in disposable replicas with shims); those that name the
Turmites or the vant-hunts tree; those that write into the repository. A match counts only where the command line is
shell code: text inside single quotes, inside double quotes outside a $( ) substitution, and the bodies of
here-documents (texts and Python programs given to a command) are not searched; so a process that a script or a
here-document program starts is not counted here. Part 2 (with --call <stamp prefix>) prints one command and its
result in full, as recorded.
usage: python3 -I session_commands_check_nsc.py <session .jsonl> <ISO start> [--call <ISO stamp prefix>]"""
import datetime, json, re, sys
path, start = sys.argv[1], sys.argv[2]
call = sys.argv[sys.argv.index('--call') + 1] if '--call' in sys.argv else None
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
short = lambda s: s.replace(SP, 'SP').replace(REPO, 'REPO')
KINDS = [
    ('lean or lake as a command word', re.compile(r'(?:^|[;&|(\n]\s*|\bnice -n \d+ |\benv |\bexec |\$\()(?:\S*/bin/)?(lake|lean)(?=\s|$)')),
    ('the verifier started directly (sh, zsh or bash ... verify_parity.sh in command position)', re.compile(r'(?:^|[;&|(\n]\s*|\bnice -n \d+ |\benv |\bexec )(?:sh|zsh|bash)\s+(?!-n\s)(?:-\S+\s+)*\S*verify_parity\S*\.sh')),
    ('a syntax check of a version of the verifier (sh -n ... verify_parity....sh: reads the script, runs nothing)', re.compile(r'(?:^|[;&|(]\s*)(?:sh|zsh|bash)\s+-n\s+\S*verify_parity\S*\.sh')),
    ('the focused shell driver started directly (sh, zsh or bash ... verify_plateau_slide_failure.sh in command position)', re.compile(r'(?:^|[;&|(\n]\s*|\bnice -n \d+ |\benv |\bexec )(?:sh|zsh|bash)\s+(?!-n\s)(?:-\S+\s+)*\S*verify_plateau_slide_failure\.sh')),
    ('the session\'s own sample of the guard started (python3 -I ... my_guard_sample_v3.py in command position; it runs a candidate of the focused driver in disposable replicas with lean and lake shims, never the real tools)',
     # the match ends after "python3 -I " (shell code); the script's path may stand in double quotes (it did, in both starts)
     re.compile(r'(?:^|[;&|(\n]\s*|\bdo\s+|\bthen\s+|&&\s*)python3 -I (?="?\S*my_guard_sample_v3\.py"?\s)')),
    ('a command naming the Turmites or the vant-hunts tree (/Users/liamwelsh/Claude/Turmites or /Users/liamwelsh/Claude/vant-hunts as a path; the session\'s scratchpad and its record lie elsewhere, under /private/tmp and ~/.claude, in folders whose NAMES contain the word Turmites)',
     re.compile(r'/Users/liamwelsh/Claude/(?:Turmites|vant-hunts)(?=/|\s|$|["\')])')),
    ('a write into the repository (git switch, checkout, add, commit, push, reset, restore, merge, rebase, rm, mv, clean, tag or stash other than their listings, or branch with a name or a changing option; cp, mv, install, mkdir, tee, rm or a redirection with a repository destination)',
     re.compile(r'git -C \S+ (switch|checkout|add|commit|push|reset|restore|merge(?!-base)|rebase|rm|mv|clean|tag\s+(?!--list|-l\b)[^\s|;&)]|stash\s+(?!list\b)\S|stash\s*(?=$|[;&|)])|branch\s+-[dDmMcCf]|branch\s+[^-\s])'
                r'|\b(?:cp|mv|install|mkdir|tee|rm)\s[^|;&]*\s(?:REPO|/Users/liamwelsh/Claude/turmite-lean)/\S'
                r'|>\s*(?:REPO|/Users/liamwelsh/Claude/turmite-lean)/\S')),
]
def shell_code(cmd):
    """One flag per character: True where the character is shell code (see the docstring)."""
    flags = [True] * len(cmd)
    i, n = 0, len(cmd)
    stack = []            # 'd' = inside double quotes, 'p' = inside $( ) or ( )
    pending = []          # here-document tags waiting for the end of the current line
    while i < n:
        c = cmd[i]
        top = stack[-1] if stack else None
        if top == 'd':
            if c == '\\' and i + 1 < n:
                flags[i] = flags[i + 1] = False; i += 2; continue
            if c == '"':
                flags[i] = False; stack.pop(); i += 1; continue
            if c == '$' and cmd[i + 1:i + 2] == '(':
                stack.append('p'); i += 2; continue
            flags[i] = False; i += 1; continue
        if c == "'":
            j = cmd.find("'", i + 1)
            j = n - 1 if j < 0 else j
            for k in range(i, j + 1): flags[k] = False
            i = j + 1; continue
        if c == '"':
            flags[i] = False; stack.append('d'); i += 1; continue
        if c == '\\' and i + 1 < n:
            i += 2; continue
        if c == '(':
            stack.append('p'); i += 1; continue
        if c == ')' and top == 'p':
            stack.pop(); i += 1; continue
        if c == '<' and cmd[i:i + 2] == '<<' and cmd[i:i + 3] != '<<<':
            m = re.match(r"<<-?\s*(['\"]?)([A-Za-z_][A-Za-z_0-9]*)\1", cmd[i:])
            if m:
                pending.append(m.group(2)); i += m.end(); continue
        if c == '\n' and pending:
            for tag in pending:
                m = re.compile(r'^' + re.escape(tag) + r'[ \t]*$', re.M).search(cmd, i + 1)
                end = m.start() if m else n
                for k in range(i + 1, end): flags[k] = False
                i = (m.end() if m else n) - 1
            pending = []
            i += 1; continue
        i += 1
    return flags
uses, results = [], {}
for line in open(path, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    c = (r.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    for x in c:
        if not isinstance(x, dict): continue
        if r.get('type') == 'assistant' and x.get('type') == 'tool_use' and x.get('name') == 'Bash':
            uses.append((ts, x.get('id'), (x.get('input') or {}).get('command', '')))
        if x.get('type') == 'tool_result':
            t = x.get('content')
            results[x.get('tool_use_id')] = t if isinstance(t, str) else '\n'.join(y.get('text', '') for y in (t or []) if isinstance(y, dict))
if call is None:
    print('written %s' % datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'))
    print('the session\'s Bash commands since %s: %d (first %s, last %s)' % (start, len(uses), uses[0][0][:19] + 'Z', uses[-1][0][:19] + 'Z'))
    codes = {i: shell_code(cmd) for _, i, cmd in uses}
    for label, rx in KINDS:
        hits, literal = [], 0
        for ts, i, cmd in uses:
            ms = list(rx.finditer(cmd))
            real = [m for m in ms if codes[i][m.end() - 1]]
            literal += len(ms) - len(real)
            if real: hits.append((ts, cmd, real[0]))
        print('== %s: %d command(s) | matches inside quoted text or here-document bodies, not counted: %d' % (label, len(hits), literal))
        for ts, cmd, m in hits:
            print('   %sZ  ...%s...' % (ts[:19], short(cmd[max(0, m.start() - 60):m.end() + 150]).replace('\n', ' ')))
else:
    found = [(ts, i, cmd) for ts, i, cmd in uses if ts.startswith(call)]
    assert len(found) == 1, [f[0] for f in found]
    ts, i, cmd = found[0]
    print('The session\'s Bash command with the stamp %s, as its record holds it, and the result that the tool returned.' % ts)
    print('(SP = the session\'s scratchpad, REPO = the repository; nothing else is changed.)')
    print('===== command =====')
    print(short(cmd))
    print('===== result =====')
    print(short(results.get(i, '(no result recorded)')))
