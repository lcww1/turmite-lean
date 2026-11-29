#!/usr/bin/env python3
"""Orchestrator (kernel identities, empty-directory guard): which of the session's scripts in this milestone's
evidence folder are copies of the previous milestone's. Compares each script that the session stages (its scratch
source) with the file named beside it in the previous milestone's evidence folder as committed at 06fc1f00
(docs/m2_audit_names_guard_identity_anchor_e_evidence/, read with `git cat-file`), and prints which milestone, if any,
the first six lines of each script name. Reads only; writes nothing.
Usage: python3 -I copied_scripts_check.py"""
import difflib, re, subprocess
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
BASE = '06fc1f001bd232dd2ffccab1822e9a680baa9cd0'
PREV = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
# (name in this milestone's evidence folder, scratch source, name in the previous milestone's evidence folder)
S = [
    ('process/extract_commission.py', 'review_kie/extract_commission.py', 'process/extract_commission.py'),
    ('process/compose_verbatim.py', 'review_kie/compose_verbatim.py', 'process/compose_verbatim.py'),
    ('process/extract_sent.py', 'review_kie/extract_sent.py', 'process/extract_sent.py'),
    ('process/find_send_stamp.py', 'review_kie/find_send_stamp.py', None),
    ('process/audit_phase.py', 'review_kie/audit_phase.py', 'process/audit_phase.py'),
    ('process/paths_touched.py', 'review_kie/paths_touched.py', 'process/paths_touched.py'),
    ('process/relative_paths.py', 'review_kie/relative_paths.py', 'process/relative_paths.py'),
    ('process/multi_call_messages.py', 'review_kie/multi_call_messages.py', 'process/multi_call_messages.py'),
    ('process/make_audits_file.sh.txt', 'review_kie/make_audits_file.sh', 'process/make_audits_file.sh.txt'),
    ('process/make_audits_all.sh.txt', 'review_kie/make_audits_all.sh', 'process/make_audits_all.sh.txt'),
    ('process/show_hits.py', 'review_kie/show_hits.py', None),
    ('process/bash_timeline.py', 'review_kie/bash_timeline.py', None),
    ('process/my_errors.py', 'review_kie/my_errors.py', 'process/my_errors.py'),
    ('process/my_commands.py', 'review_kie/my_commands.py', None),
    ('process/baseline_script.sh.txt', 'review_kie/baseline.sh', 'process/baseline_script.sh.txt'),
    ('process/check_script.sh.txt', 'review_kie/check.sh', 'process/check_script.sh.txt'),
    ('process/stage_kie.py', 'review_kie/stage_kie.py', 'process/stage_nfa.py'),
    ('process/make_stage_inputs.sh.txt', 'review_kie/make_stage_inputs.sh', None),
    ('process/readme_names_check.py', 'review_kie/readme_names_check.py', None),
    ('orchestrator_checks/thirteen_outputs_check.py', 'review_kie/thirteen_outputs_check.py', 'orchestrator_checks/thirteen_outputs_check.py'),
    ('orchestrator_checks/my_stream_check.py', 'review_kie/my_stream_check.py', None),
    ('orchestrator_checks/production_run_writes_check.sh.txt', 'review_kie/production_run_writes_check.sh', 'orchestrator_checks/production_run_writes_check.sh.txt'),
    ('orchestrator_checks/my_guard_spot.py', 'review_kie/my_guard_spot.py', None),
    ('orchestrator_checks/no_eval_check.sh.txt', 'review_kie/no_eval_check.sh', None),
    ('orchestrator_checks/session_commands_check.py', 'review_kie/session_commands_check.py', None),
    ('orchestrator_checks/copied_scripts_check.py', 'review_kie/copied_scripts_check.py', 'orchestrator_checks/copied_scripts_check.py'),
]
NAMES = [('the plateau terminal-sliding milestone', re.compile(r'plateau terminal[- ]sliding', re.I)),
         ('the milestone of the verifier repairs and terminal contact', re.compile(r'verifier repairs? and (the paper audit of )?terminal (companion )?contact|verifier-repair', re.I)),
         ('the previous milestone (audit names, guard identity, anchor E)', re.compile(r'audit[- ]names', re.I)),
         ('this milestone', re.compile(r'kernel (declaration )?identities|empty-directory[- ]guard|\(kie\)', re.I))]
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
    print('%-56s %s | its first six lines name: %s' % (name, rel, '; '.join(named)))
print('scripts compared: %d | byte-identical to the previous milestone\'s file of the SAME name: %d' % (len(S), len(same)))
for n in same: print('   ' + n)
