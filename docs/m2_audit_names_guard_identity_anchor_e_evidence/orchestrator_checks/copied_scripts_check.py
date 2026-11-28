#!/usr/bin/env python3
"""Orchestrator (audit names, guard identity, anchor E): which of the session's scripts in this milestone's evidence
folder are copies of the previous milestone's. Compares each script that the session stages (its scratch source)
with the file of the same name in the previous milestone's evidence folder as committed at 6a1e91bf
(docs/m2_verifier_repair_terminal_contact_evidence/, read with `git cat-file`), and prints which earlier milestone,
if any, the first six lines of each script name. Reads only; writes nothing.
Usage: python3 -I copied_scripts_check.py"""
import difflib, re, subprocess
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
BASE = '6a1e91bf344d31377b2092c60f1bfd6af513984b'
PREV = 'docs/m2_verifier_repair_terminal_contact_evidence/'
# (name in this milestone's evidence folder, scratch source, name in the previous milestone's evidence folder)
S = [
    ('process/extract_commission.py', 'review_nfa/extract_commission.py', 'process/extract_commission.py'),
    ('process/compose_verbatim.py', 'review_nfa/compose_verbatim.py', 'process/compose_verbatim.py'),
    ('process/audit_phase.py', 'review_nfa/audit_phase.py', 'process/audit_phase.py'),
    ('process/paths_touched.py', 'review_nfa/paths_touched.py', 'process/paths_touched.py'),
    ('process/relative_paths.py', 'review_nfa/relative_paths.py', 'process/relative_paths.py'),
    ('process/multi_call_messages.py', 'review_nfa/multi_call_messages.py', 'process/multi_call_messages.py'),
    ('process/make_audits_file.sh.txt', 'review_nfa/make_audits_file.sh', 'process/make_audits_file.sh.txt'),
    ('process/make_audits_all.sh.txt', 'review_nfa/make_audits_all.sh', 'process/make_audits_all.sh.txt'),
    ('process/my_errors.py', 'review_nfa/my_errors.py', 'process/my_errors.py'),
    ('process/extract_sent.py', 'review_nfa/extract_sent.py', 'process/extract_sent.py'),
    ('process/baseline_script.sh.txt', 'review_nfa/baseline.sh', 'process/baseline_script.sh.txt'),
    ('process/check_script.sh.txt', 'review_nfa/check.sh', 'process/check_script.sh.txt'),
    ('process/stage_nfa.py', 'review_nfa/stage_nfa.py', 'process/stage_vrc.py'),
    ('process/build_texts_v2.py', 'review_nfa/build_texts_v2.py', None),
    ('process/build_texts_v3.py', 'review_nfa/build_texts_v3.py', None),
    ('process/build_texts_v4.py', 'review_nfa/build_texts_v4.py', None),
    ('orchestrator_checks/thirteen_outputs_check.py', 'review_nfa/thirteen_outputs_check.py', 'orchestrator_checks/thirteen_outputs_check.py'),
    ('orchestrator_checks/cite_check_prev_report.py', 'review_nfa/cite_check_prev_report.py', 'orchestrator_checks/cite_check_vrc.py'),
    ('orchestrator_checks/production_run_writes_check.sh.txt', 'review_nfa/production_run_writes_check.sh', None),
    ('orchestrator_checks/copied_scripts_check.py', 'review_nfa/copied_scripts_check.py', None),
]
NAMES = [('the plateau terminal-sliding milestone', re.compile(r'plateau terminal[- ]sliding', re.I)),
         ('the previous milestone (verifier repairs and terminal contact)', re.compile(r'verifier repairs? and (the paper audit of )?terminal (companion )?contact|verifier-repair', re.I)),
         ('this milestone', re.compile(r'audit[- ]names', re.I))]
def prev(rel):
    r = subprocess.run(['git', '-C', REPO, 'cat-file', 'blob', BASE + ':' + PREV + rel], capture_output=True)
    return r.stdout if r.returncode == 0 else None
same = []
for name, src, old in S:
    b = open(SP + '/' + src, 'rb').read()
    head = b''.join(b.split(b'\n')[:6]).decode('utf-8', 'replace')
    named = [label for label, rx in NAMES if rx.search(head)] or ['no milestone']
    if old is None:
        rel = 'new in this milestone (no counterpart compared)'
    else:
        o = prev(old)
        if o is None:
            rel = 'NO FILE %s%s at the baseline' % (PREV, old)
        elif o == b:
            rel = 'byte-identical to the previous milestone\'s %s' % old
            if old == name: same.append(name)
        else:
            n = sum(1 for l in difflib.unified_diff(o.decode().splitlines(), b.decode().splitlines(), lineterm='', n=0) if l[:1] in '+-' and l[:3] not in ('+++', '---'))
            rel = 'adapted from the previous milestone\'s %s (%d changed lines)' % (old, n)
    print('%-52s %s | its first six lines name: %s' % (name, rel, '; '.join(named)))
print('byte-identical to the previous milestone\'s file of the SAME name: %d' % len(same))
for n in same: print('   ' + n)
