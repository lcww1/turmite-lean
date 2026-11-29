#!/usr/bin/env python3
"""Orchestrator (independent inventory, case-mode fallback): which of the session's scripts in this milestone's
evidence folder are copies of the previous milestone's. Compares each script that the session stages (its scratch
source) with the file named beside it in the previous milestone's evidence folder as committed at ccf81af0
(docs/m2_kernel_identities_empty_directory_guard_evidence/, read with `git cat-file`), and prints which milestone, if any,
the first six lines of each script name. Reads only; writes nothing.
Usage: python3 -I copied_scripts_check.py"""
import difflib, re, subprocess
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
BASE = 'ccf81af043c113bb6f9881f75bd38122aead6e2c'
PREV = 'docs/m2_kernel_identities_empty_directory_guard_evidence/'
# (name in this milestone's evidence folder, scratch source, name in the previous milestone's evidence folder)
S = [
    ('process/extract_commission.py', 'review_iif/extract_commission.py', 'process/extract_commission.py'),
    ('process/compose_verbatim.py', 'review_iif/compose_verbatim.py', 'process/compose_verbatim.py'),
    ('process/extract_sent.py', 'review_iif/extract_sent.py', 'process/extract_sent.py'),
    ('process/find_send_stamp.py', 'review_iif/find_send_stamp.py', 'process/find_send_stamp.py'),
    ('process/audit_phase.py', 'review_iif/audit_phase.py', 'process/audit_phase.py'),
    ('process/paths_touched.py', 'review_iif/paths_touched.py', 'process/paths_touched.py'),
    ('process/relative_paths.py', 'review_iif/relative_paths.py', 'process/relative_paths.py'),
    ('process/multi_call_messages.py', 'review_iif/multi_call_messages.py', 'process/multi_call_messages.py'),
    ('process/make_audits_file.sh.txt', 'review_iif/make_audits_file.sh', 'process/make_audits_file.sh.txt'),
    ('process/make_audits_all.sh.txt', 'review_iif/make_audits_all.sh', 'process/make_audits_all.sh.txt'),
    ('process/show_hits.py', 'review_iif/show_hits.py', 'process/show_hits.py'),
    ('process/find_hits.py', 'review_iif/find_hits.py', None),
    ('process/bash_timeline.py', 'review_iif/bash_timeline.py', 'process/bash_timeline.py'),
    ('process/my_errors.py', 'review_iif/my_errors.py', 'process/my_errors.py'),
    ('process/my_commands.py', 'review_iif/my_commands.py', 'process/my_commands.py'),
    ('process/baseline_script.sh.txt', 'review_iif/baseline.sh', 'process/baseline_script.sh.txt'),
    ('process/check_script.sh.txt', 'review_iif/check.sh', 'process/check_script.sh.txt'),
    ('process/stage_iif.py', 'review_iif/stage_iif.py', 'process/stage_kie.py'),
    ('process/make_stage_inputs.sh.txt', 'review_iif/make_stage_inputs.sh', 'process/make_stage_inputs.sh.txt'),
    ('process/readme_names_check.py', 'review_iif/readme_names_check.py', 'process/readme_names_check.py'),
    ('orchestrator_checks/fourteen_outputs_check.py', 'review_iif/fourteen_outputs_check.py', 'orchestrator_checks/thirteen_outputs_check.py'),
    ('orchestrator_checks/production_run_writes_check.sh.txt', 'review_iif/production_run_writes_check.sh', 'orchestrator_checks/production_run_writes_check.sh.txt'),
    ('orchestrator_checks/my_mutants_check.py', 'review_iif/my_mutants_check.py', None),
    ('orchestrator_checks/my_fault_spot.py', 'review_iif/my_fault_spot.py', None),
    ('orchestrator_checks/my_fault_spot_v2.py', 'review_iif/my_fault_spot_v2.py', None),
    ('orchestrator_checks/no_eval_check.sh.txt', 'review_iif/no_eval_check.sh', 'orchestrator_checks/no_eval_check.sh.txt'),
    ('orchestrator_checks/session_commands_check.py', 'review_iif/session_commands_check.py', 'orchestrator_checks/session_commands_check.py'),
    ('orchestrator_checks/copied_scripts_check.py', 'review_iif/copied_scripts_check.py', 'orchestrator_checks/copied_scripts_check.py'),
]
NAMES = [('the plateau terminal-sliding milestone', re.compile(r'plateau terminal[- ]sliding', re.I)),
         ('the milestone of the verifier repairs and terminal contact', re.compile(r'verifier repairs? and (the paper audit of )?terminal (companion )?contact|verifier-repair', re.I)),
         ('the milestone before the previous one (audit names, guard identity, anchor E)', re.compile(r'audit[- ]names', re.I)),
         ('the previous milestone (kernel identities, empty-directory guard)', re.compile(r'kernel (declaration )?identities|empty-directory[- ]guard|\(kie\)', re.I)),
         ('this milestone', re.compile(r'independent (kernel )?inventory|case-mode[- ]fallback|\(iif\)', re.I))]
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
