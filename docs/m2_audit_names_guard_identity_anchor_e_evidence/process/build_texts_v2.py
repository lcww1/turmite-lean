#!/usr/bin/env python3
"""Build the SECOND versions of the session's two texts (evidence README, commit message) from the first versions by
exact passage replacements (matched up to white space), re-wrapping only the block (heading, paragraph or list item)
in which a replacement falls.  Usage: python3 -I build_texts_v2.py <SP>.  Writes SP/nfa_final/v2/."""
import sys, re, textwrap, difflib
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
 # P1-1, P1-2 (first half), P1-3
 ("adapted the previous milestone's control scripts, ran the observation run and both control suites twice (on each version), in both file-system modes, with the two full runs of the repaired entry point inside each run of the name controls, placed the verifier by one command",
  "adapted two of the previous milestone's control scripts and wrote three new ones, ran the observation run, the guard controls twice (on each version) in both file-system modes, and the name controls twice (on each version), each with two full runs of the repaired entry point in an isolated copy, placed the verifier by one command"),
 ("read the session's B5/B7 text three times before it was applied and applied it by one command, wrote this milestone's report,",
  "read the session's B5/B7 text three times before it was applied, applied it to a copy by its script and placed the result by one command, wrote this milestone's report,"),
 # the session's own re-reading (its failure 7): the acts that changed the repository, by party
 ("and read the session's texts adversarially.",
  "read the session's texts adversarially, placed the evidence files of both staging trees, and made the one commit (one `git add` of an explicit path list, one `git commit`) on the session's go-ahead."),
 ("- **The session** checked the starting point, took the preservation baseline, placed the commission's record,",
  "- **The session** checked the starting point, took the preservation baseline, created the branch, placed the commission's record,"),
 # P1-2
 ("The scripts are adaptations of the previous milestone's controls: `guard_controls_nfa.py` (a replica of stand-in archives with shimmed `lean`/`lake`, every case against the script of `6a1e91bf` and the script under test), `cs_mode_nfa.py` (the same matrix on a disposable case-sensitive APFS disk image that it creates, attaches and detaches), `compare_modes_nfa.py`, `compare_runs_v1_v2_nfa.py`, and `audit_controls_nfa.py` (an isolated copy of the sources with the fixtures `«review anchor»`, `PaperReview.ordinaryName` and an imported declaration named in the stage's namespace).",
  "Two scripts are adaptations of the previous milestone's controls: `guard_controls_nfa.py` (a replica of stand-in archives with shimmed `lean`/`lake`, every case against the script of `6a1e91bf` and the script under test) and `audit_controls_nfa.py` (an isolated copy of the sources with the fixtures `«review anchor»`, `PaperReview.ordinaryName` and an imported declaration named in the stage's namespace). Three are new: `cs_mode_nfa.py` (the same guard matrix on a disposable case-sensitive APFS disk image that it creates, attaches and detaches), `compare_modes_nfa.py` and `compare_runs_v1_v2_nfa.py`."),
 # P1-4
 ("the cases that differ between the two verifier versions,",
  "the cases whose outcome or standard error differs between the verifier of `6a1e91bf` and the final one,"),
 # P1-8
 ("and the citation check of the whole edited report.",
  "and the citation check of the whole edited report (its second version; the first, which printed an inexact offset for the commission's lines, is in `process/subagent/`)."),
 # P1-5 (the description stays true because the subagent's generator gets a second version that appends the session's list)
 ("`failures_and_reruns.txt` — the failures, reruns and breaches of both parties, generated at the end by its script from its logs and from the session's list as given — with that script.",
  "`failures_and_reruns.txt` — the failures, reruns and breaches of both parties, generated at the end by its script (second version): the subagent's part from its logs, the session's part its last list appended verbatim — with both versions of that script."),
 # P1-6, P1-7
 ("Run in this milestone, all by the subagent: one observation run (the stage build and the inventory in an isolated copy); the guard controls twice in each of the two file-system modes; the name controls twice, each with two full runs of the repaired entry point in an isolated copy; the one production run. Read-only checks by both parties.",
  "Run in this milestone, all by the subagent: one observation run (the stage build, the inventory, the statement generator and the statement check in an isolated copy); the guard controls twice in each of the two file-system modes; the name controls twice, each with two full runs of the repaired entry point in an isolated copy; the one production run. Writes into the repository, by party: the session created the branch and placed the commission's record (one command each); the subagent placed the verifier, made the production run (which wrote the thirteen outputs), placed the edited report and the evidence files, and made the commit. The controls wrote in scratch folders and on the disposable disk image; the session's probe (see above) wrote in its scratch folder. By the session's state checks (`orchestrator_checks/`: after each phase and before the final placement) no tracked file of the baseline other than `scripts/verify_parity.sh` and the previous report differs from the baseline, and the author's untracked files are unchanged; its script audits of the subagent's record (`process/`: after each phase up to the placement) count the subagent's repository-writing commands."),
]
MESSAGE = [
 # one line of the first version was over 72 characters: re-wrap its paragraph (no word changes)
 ("What changed. Two tracked files of the baseline:", "What changed. Two tracked files of the baseline:"),
 # P1-11
 ("a reserved name spelled differently reserves a destination only when both would name the same entry of docs/.",
  "a reserved name spelled differently reserves the destination only when the destination's component beneath docs/ and that name would name the same entry of docs/."),
 # P1-9
 ("applied the report edit and placed the files;",
  "applied the report edit to a copy and placed the verifier and the edited report, one cp each, and the staged evidence files;"),
 # P1-10
 ("it ran its own read-only checks and reviewed the work.",
  "it created the branch, placed the commission's record, ran its own read-only checks (and, before the brief, one disk-image probe in its scratch folder) and reviewed the work."),
 ("adversarially; and wrote this milestone's report.",
  "adversarially; wrote this milestone's report; and made this commit (one git add of an explicit path list, one git commit) on the session's go-ahead."),
]
log = []
for name, pairs, width in (('evidence_README.md', README, 118), ('commit_message.txt', MESSAGE, 72)):
    a = open(SP + '/nfa_final/v1/' + name, encoding='utf-8').read()
    b = apply(a, pairs, width)
    open(SP + '/nfa_final/v2/' + name, 'w', encoding='utf-8').write(b)
    L = b.split('\n')
    over = [(i + 1, len(l)) for i, l in enumerate(L) if len(l) > width and not l.startswith('Attribution:')]
    heads_a = [l for l in a.split('\n') if l.startswith('#')]
    heads_b = [l for l in L if l.startswith('#')]
    print(name, '| lines', len(L) - 1, '| over width', width, ':', over, '| one final line break:', b.endswith('\n') and not b.endswith('\n\n'), '| headings unchanged:', heads_a == heads_b, len(heads_b), '| longest line of the first version:', max(len(l) for l in a.split('\n') if not l.startswith('Attribution:')))
    d = list(difflib.unified_diff(a.splitlines(keepends=True), b.splitlines(keepends=True), 'v1/' + name, 'v2/' + name, n=0))
    log.append("===== %s: first version -> second version (the session's answer to the subagent's first reading, P1-1 to P1-11, and its own re-reading: the acts that changed the repository, by party%s) =====\n" % (name, '; also one paragraph re-wrapped because a line of the first version was over 72 characters' if name.startswith('commit') else ''))
    log.extend(d)
    print('  changed hunks:', sum(1 for x in d if x.startswith('@@')))
open(SP + '/nfa_final/v2/changes_v1_to_v2.txt', 'w', encoding='utf-8').write(''.join(log))
c = open(SP + '/nfa_final/v2/commit_message.txt', encoding='utf-8').read()
c1 = open(SP + '/nfa_final/v1/commit_message.txt', encoding='utf-8').read()
print('title', len(c.split('\n')[0]), '| last three lines kept:', c.rstrip('\n').split('\n')[-4:] == c1.rstrip('\n').split('\n')[-4:])
print('first version, lines over 72:', [(i + 1, len(l)) for i, l in enumerate(c1.split('\n')) if len(l) > 72 and not l.startswith('Attribution:')])
