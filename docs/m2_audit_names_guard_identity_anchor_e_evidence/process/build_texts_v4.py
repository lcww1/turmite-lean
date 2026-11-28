#!/usr/bin/env python3
"""Build the FOURTH version of the session's evidence README from the third by exact passage replacements (matched up
to white space), re-wrapping only the block (paragraph or list item) in which a replacement falls. It answers the
subagent's check of the third versions (P3-1 to P3-4), which stopped the placement, and brings the description of
the session's own files up to date for the second part of the placement phase. The commit message has no finding:
its third version is the final one.  Usage: python3 -I build_texts_v4.py <SP>.  Writes SP/nfa_final/v4/."""
import sys, re, textwrap, difflib, os
SP = sys.argv[1]
def ws(s): return re.sub(r'\s+', ' ', s).strip()
def blocks(text):
    out, cur, kind = [], [], None
    def flush():
        nonlocal cur, kind
        if cur: out.append((kind, cur))
        cur, kind = [], None
    for l in text.split('\n'):
        if l.strip() == '':
            flush(); out.append(('blank', [l]))
        elif l.startswith('#'):
            flush(); out.append(('heading', [l]))
        elif l.startswith('- '):
            flush(); cur, kind = [l], 'item'
        elif kind == 'item' and l.startswith('  '):
            cur.append(l)
        elif kind == 'para':
            cur.append(l)
        else:
            flush(); cur, kind = [l], 'para'
    flush()
    return out
def apply(text, pairs, width):
    bl = blocks(text)
    assert '\n'.join(l for _, ls in bl for l in ls) == text
    for old, new in pairs:
        hits = [i for i, (k, ls) in enumerate(bl) if k in ('para', 'item') and ws(old) in ws('\n'.join(ls))]
        assert len(hits) == 1, (old[:60], len(hits))
        i = hits[0]
        k, ls = bl[i]
        flat = ws('\n'.join(ls))
        assert flat.count(ws(old)) == 1
        flat = flat.replace(ws(old), ws(new))
        if k == 'item':
            w = textwrap.wrap(flat[2:], width=width - 2, break_long_words=False, break_on_hyphens=False)
            ls = ['- ' + w[0]] + ['  ' + x for x in w[1:]]
        else:
            ls = textwrap.wrap(flat, width=width, break_long_words=False, break_on_hyphens=False)
        bl[i] = (k, ls)
    return '\n'.join(l for _, ls in bl for l in ls)
README = [
 # P3-1
 ("The outputs of the session's state check (`check.sh`, read-only; it re-hashes every file of the three lists)",
  "The outputs of the session's state check (its script is `process/check_script.sh.txt`, read-only; it re-hashes every file of the three lists)"),
 # P3-2 (with the session's own comparison, orchestrator_checks/copied_scripts_check_output.txt)
 ("Some of the session's scripts are the previous milestone's, copied unchanged, and still carry its name in their headers.",
  "Ten of the session's scripts in `process/` are byte-for-byte copies of the files of the same names in the previous milestone's `process/` folder (`orchestrator_checks/copied_scripts_check_output.txt` lists them); of these, `extract_commission.py`, `compose_verbatim.py` and `baseline_script.sh.txt` still carry the name of the plateau terminal-sliding milestone in their headers, and `extract_sent.py` that of the previous milestone."),
 # P3-3 and P3-4 (the first part of Phase 5 stopped before any placement, so its message is among the messages now)
 ("the messages that started the subagent and its phases up to Phase 4 (the message of the placement phase only points to its brief); a snapshot of the session's clock; the script audits of the subagent's record and their scripts;",
  "the messages that started the subagent and its phases up to the first part of Phase 5, which stopped before any placement (the message that resumed the placement was sent after this tree was built; it points to its brief and repeats its main rules), with the script that extracted them from the session's record (`extract_sent.py`); a snapshot of the session's clock; the script audits of the subagent's record and their scripts; the script that lists the session's own error-flagged tool results (`my_errors.py`);"),
 # the session's own files, brought up to date
 ("the scripts that built the second and third versions of its two texts;",
  "the scripts that built the second and third versions of its two texts and the fourth version of this README;"),
 ("In `process/briefs/`: the briefs of Phases 1 to 5 (the fifth is the placement) with the session's lists of its own failures;",
  "In `process/briefs/`: the briefs of Phases 1 to 5 (the fifth, the placement, has two: its first part stopped at the subagent's check of the third versions of the session's texts, before anything was placed) with the session's lists of its own failures;"),
 ("In `process/session_text_versions/`: the earlier versions of this README and of the commit message with the lists of changes.",
  "In `process/session_text_versions/`: the three earlier versions of this README and the two earlier versions of the commit message, with the lists of changes."),
 ("its check of their third versions (`check_of_session_texts_v3.txt`) and",
  "its check of their third versions (`check_of_session_texts_v3.txt`), which stopped the placement, its check of this README's fourth version (`check_of_session_texts_v4.txt`) and"),
 ("`production_run_writes_check.sh.txt` with its output (what the production run wrote in the repository, by modification time).",
  "`production_run_writes_check.sh.txt` with its output (what the production run wrote in the repository, by modification time); `copied_scripts_check.py` with its output (which of the session's scripts are copies of the previous milestone's)."),
]
os.makedirs(SP + '/nfa_final/v4', exist_ok=True)
name, width = 'evidence_README.md', 118
a = open(SP + '/nfa_final/v3/' + name, encoding='utf-8').read()
b = apply(a, README, width)
open(SP + '/nfa_final/v4/' + name, 'w', encoding='utf-8').write(b)
L = b.split('\n')
print(name, '| lines', len(L) - 1, '| over width', width, ':', [(i + 1, len(l)) for i, l in enumerate(L) if len(l) > width],
      '| one final line break:', b.endswith('\n') and not b.endswith('\n\n'),
      '| headings unchanged:', [l for l in a.split('\n') if l.startswith('#')] == [l for l in L if l.startswith('#')])
d = list(difflib.unified_diff(a.splitlines(keepends=True), b.splitlines(keepends=True), 'v3/' + name, 'v4/' + name, n=0))
log = ["===== %s: third version -> fourth version (the session's answer to the subagent's check of the third versions, P3-1 to P3-4; also the description of the session's own files brought up to date; the commit message is unchanged) =====\n" % name] + d
print('  changed hunks:', sum(1 for x in d if x.startswith('@@')))
open(SP + '/nfa_final/v4/changes_v3_to_v4.txt', 'w', encoding='utf-8').write(''.join(log))
