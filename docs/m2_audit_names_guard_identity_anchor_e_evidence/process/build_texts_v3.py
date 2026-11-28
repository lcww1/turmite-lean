#!/usr/bin/env python3
"""Build the THIRD versions of the session's two texts (evidence README, commit message) from the second versions by
exact passage replacements (matched up to white space), re-wrapping only the block (paragraph or list item) in which
a replacement falls. They answer the subagent's second reading (P2-1 to P2-8) and bring the README's description of
the session's own files up to date.  Usage: python3 -I build_texts_v3.py <SP>.  Writes SP/nfa_final/v3/."""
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
 # P2-1 (Who did what)
 ("wrote this milestone's report, read the session's texts adversarially, placed the evidence files of both staging trees, and made the one commit",
  "wrote this milestone's report and placed it, read the session's texts adversarially, placed the evidence files of both staging trees, and made the one commit"),
 # P2-1, P2-2 (with the session's own look at .lake), P2-3
 ("the subagent placed the verifier, made the production run (which wrote the thirteen outputs), placed the edited report and the evidence files, and made the commit. The controls wrote in scratch folders and on the disposable disk image; the session's probe (see above) wrote in its scratch folder.",
  "the subagent placed the verifier, made the production run (which created the evidence folder with the thirteen outputs and rewrote six tracked statement files under `scripts/` with unchanged content; by the session's look afterwards no file under `.lake/` has a modification time inside the run's window: `orchestrator_checks/production_run_writes_check_output.txt`), placed the edited report, this milestone's report and the evidence files, and made the commit. The observation run and the controls wrote in the subagent's scratch folders and on the disposable disk image; the session's probe (see above) wrote in its scratch folder."),
 # P2-4
 ("`failures_and_reruns.txt` — the failures, reruns and breaches of both parties, generated at the end by its script (second version): the subagent's part from its logs, the session's part its last list appended verbatim — with both versions of that script.",
  "`failures_and_reruns.txt` — generated at the end by its script (second version): the subagent's part from its two logs (its failures, reruns and breaches, and its records of harness displays and context compactions), then the session's last list of its own failures, appended verbatim — with both versions of that script."),
 # P2-5
 ("with sha256 and size, written last by the subagent's script.",
  "with sha256 and size, made by the subagent's script after both staging trees were placed and placed last, by one `install`."),
 # P2-6
 ("`audit_controls_nfa.py` (an isolated copy of the sources with the fixtures `«review anchor»`, `PaperReview.ordinaryName` and an imported declaration named in the stage's namespace)",
  "`audit_controls_nfa.py` (an isolated copy of the sources with its fixtures, among them `«review anchor»`, `PaperReview.ordinaryName`, an imported declaration named in the stage's namespace and a forbidden dependency)"),
 # the session's own files, brought up to date (no finding of the reading)
 ("the session's reading of this milestone's report; `commit_message.txt`.",
  "the session's two readings of this milestone's report; its decisions on the subagent's readings (`session_decisions_on_readings.txt`); the scripts that built the second and third versions of its two texts; `commit_message.txt`. Some of the session's scripts are the previous milestone's, copied unchanged, and still carry its name in their headers."),
 ("its readings of the session's texts (`review_of_session_texts_pass1.txt`, …) and",
  "its two readings of the session's texts (`review_of_session_texts_pass1.txt`, `review_of_session_texts_pass2.txt`), its check of their third versions (`check_of_session_texts_v3.txt`) and"),
 ("read its diff of the verifier, its findings and this milestone's report in full,",
  "read its diff of the verifier and its findings in full, and this milestone's report (the first two versions in full, the third by its complete diff against the second),"),
 ("the messages that started the subagent and its phases;",
  "the messages that started the subagent and its phases up to Phase 4 (the message of the placement phase only points to its brief);"),
 ("In `process/briefs/`: the briefs of every phase with the session's lists of its own failures.",
  "In `process/briefs/`: the briefs of Phases 1 to 5 (the fifth is the placement) with the session's lists of its own failures; the brief for the commit is written after the placement and is not here."),
 ("the session's citation checks.",
  "the session's citation check of the edited report with its script; `production_run_writes_check.sh.txt` with its output (what the production run wrote in the repository, by modification time)."),
]
MESSAGE = [
 # P2-7
 ("placed the verifier and the edited report, one cp each, and the staged evidence files;",
  "placed the verifier and the edited report, one cp each, this milestone's report and the staged evidence files;"),
 # P2-8
 ("An observation run of the stage inventory in an isolated copy;",
  "An observation run (the stage build, the inventory, the statement generator and the statement check) in an isolated copy;"),
]
os.makedirs(SP + '/nfa_final/v3', exist_ok=True)
log = []
for name, pairs, width in (('evidence_README.md', README, 118), ('commit_message.txt', MESSAGE, 72)):
    a = open(SP + '/nfa_final/v2/' + name, encoding='utf-8').read()
    b = apply(a, pairs, width)
    open(SP + '/nfa_final/v3/' + name, 'w', encoding='utf-8').write(b)
    L = b.split('\n')
    over = [(i + 1, len(l)) for i, l in enumerate(L) if len(l) > width and not l.startswith('Attribution:')]
    heads_a = [l for l in a.split('\n') if l.startswith('#')]
    heads_b = [l for l in L if l.startswith('#')]
    print(name, '| lines', len(L) - 1, '| over width', width, ':', over, '| one final line break:', b.endswith('\n') and not b.endswith('\n\n'), '| headings unchanged:', heads_a == heads_b, len(heads_b))
    d = list(difflib.unified_diff(a.splitlines(keepends=True), b.splitlines(keepends=True), 'v2/' + name, 'v3/' + name, n=0))
    log.append("===== %s: second version -> third version (the session's answer to the subagent's second reading, P2-1 to P2-8%s) =====\n" % (name, "; also the description of the session's own files brought up to date" if name.startswith('evidence') else ''))
    log.extend(d)
    print('  changed hunks:', sum(1 for x in d if x.startswith('@@')))
open(SP + '/nfa_final/v3/changes_v2_to_v3.txt', 'w', encoding='utf-8').write(''.join(log))
c = open(SP + '/nfa_final/v3/commit_message.txt', encoding='utf-8').read()
c2 = open(SP + '/nfa_final/v2/commit_message.txt', encoding='utf-8').read()
print('title', len(c.split('\n')[0]), '| last four lines kept:', c.rstrip('\n').split('\n')[-4:] == c2.rstrip('\n').split('\n')[-4:])
