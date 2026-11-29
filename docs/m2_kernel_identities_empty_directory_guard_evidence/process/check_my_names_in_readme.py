"""check_my_names_in_readme.py -- Phase 5 step 4 (kie): the names that the session's README (third version) gives for
the subagent's files must be the names in the subagent's tree. For each name of the Phase 5 brief's list, and each
script and folder that the README names in regression/: (i) the README's text holds it between backticks (for the
two reading files the README's pattern with U+2026, matched as a pattern), and (ii) the final map A/last_map_final.tsv
holds that destination (a folder: at least one destination beneath it). Reads only; writes OUT (mode 'x'), prints it,
exits 1 on any miss.
Usage: python3 -I check_my_names_in_readme.py OUT.txt      ASCII (U+2026 is built from its code point)."""
import re, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
ELL = chr(0x2026)
README = SP + '/kie_inputs_phase5/texts/evidence_README.md'
OUT = open(sys.argv[1], 'x', encoding='utf-8')
misses = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


text = open(README, encoding='utf-8').read()
ticked = set(re.findall(r'`([^`]+)`', text))
dests = [l.split('\t')[0] for l in open(A + '/last_map_final.tsv', encoding='utf-8') if l.strip()]
# (path relative to EV, the name as the README writes it between backticks)
NAMES = [('process/readings_of_session_texts.txt', 'readings_of_session_texts.txt'),
         ('process/review_of_session_texts_pass1.txt', 'review_of_session_texts_' + ELL + '.txt'),
         ('process/review_of_session_texts_pass2.txt', 'review_of_session_texts_' + ELL + '.txt'),
         ('process/check_of_session_texts_final.txt', 'check_of_session_texts_' + ELL + '.txt'),
         ('process/failures_and_reruns.txt', 'failures_and_reruns.txt'),
         ('process/make_failures_and_reruns.py', 'make_failures_and_reruns.py'),
         ('process/subagent/', 'process/subagent/'),
         ('process/text_versions/', 'process/text_versions/'),
         ('verify_parity_output.txt', 'verify_parity_output.txt'),
         ('verifier_diff.txt', 'verifier_diff.txt'),
         ('kernelaudit_diff.txt', 'kernelaudit_diff.txt'),
         ('after_run_checks.py', 'after_run_checks.py'),
         ('after_run_checks_output.txt', 'after_run_checks_output.txt'),
         ('regression/', 'regression/'),
         ('regression/README_regression.md', 'README_regression.md'),
         ('regression/kie_audit_r2.py', 'kie_audit_r2.py'),
         ('regression/kie_guard_r2.py', 'kie_guard_r2.py'),
         ('regression/kie_guard_summary_r2.py', 'kie_guard_summary_r2.py'),
         ('regression/kie_records_concerned_r2.py', 'kie_records_concerned_r2.py'),
         ('regression/compare_r1_r2.py', 'compare_r1_r2.py'),
         ('regression/compare_r1_r2_output.txt', 'compare_r1_r2_output.txt'),
         ('regression/extract_hdiutil_log.py', 'extract_hdiutil_log.py'),
         ('regression/audit/', 'audit/'),
         ('regression/audit/logs/', 'logs/'),
         ('regression/audit/states/', 'states/'),
         ('regression/audit/blocks/', 'blocks/'),
         ('regression/audit/full_runs/', 'full_runs/'),
         ('regression/audit/fixture_run/', 'fixture_run/'),
         ('regression/guard/', 'guard/'),
         ('regression/guard/cs/', 'cs/'),
         ('regression/guard/ci/', 'ci/'),
         ('regression/first_version/', 'first_version/')]
say(f'check_my_names_in_readme.py -- {README}: {len(ticked)} distinct backticked names; {A}/last_map_final.tsv: '
    f'{len(dests)} destinations')
for rel, written in NAMES:
    in_text = written in ticked
    path = EVR + '/' + rel
    if rel.endswith('/'):
        n = sum(1 for d in dests if d.startswith(path))
        in_map = n > 0
        where = f'{n} destinations beneath it'
    else:
        in_map = path in dests
        where = 'destination present' if in_map else 'destination ABSENT'
    say(f'  {rel:45s} README `{written}`: {"named" if in_text else "NOT NAMED"} | final map: {where}')
    if not (in_text and in_map):
        misses.append(rel)
say(f'misses: {len(misses)}')
for m in misses:
    say('  ' + m)
say('Not in the tree by design: process/inventory.txt (placed last, by its own command, in step 5).')
OUT.close()
sys.exit(1 if misses else 0)
