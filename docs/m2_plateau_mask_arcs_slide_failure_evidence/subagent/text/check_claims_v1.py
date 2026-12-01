# check_claims_v1.py -- mechanical checks of figures in A/final/main_text_v1.md against the files they come from.
# Reads only (A files, the run of record's files, OPEN/targets_fixed.lean, the repository's seven new files); prints.
import hashlib
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
text = open(A + '/final/main_text_v1.md', encoding='utf-8').read()
ok = []


def check(label, condition):
    ok.append(condition)
    print(('OK   ' if condition else 'FAIL ') + label)


# the hypotheses fragments of the theorem table appear verbatim in the fixed targets
targets = open(SP + '/psf_inputs_open/targets_fixed.lean', encoding='utf-8').read()
table_rows = [l for l in text.split('\n') if l.startswith('| F')]
for row in table_rows:
    cells = row.split(' | ')
    hyps = re.findall(r'`([^`]+)`', cells[3])
    for h in hyps:
        check('hypothesis fragment in targets_fixed.lean: ' + h, h in targets)
# the statements block equals the run of record's file
statements = open(REPO + 'docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/'
                  'plateau_slide_failure_theorem_statements.txt', encoding='utf-8').read()
check('statements block is the run of record file verbatim', ('```text\n' + statements + '```') in text)
# the inventory line equals line 1166 of the run output
run = open(A + '/verify_parity_run.txt', encoding='utf-8').read().split('\n')
check('line 1166 of the verifier output is quoted verbatim', run[1165] in text and
      run[1165].startswith('Independent kernel inventory:'))
check('verifier output has 1,182 lines', len(run) - 1 == 1182)
check('line 1182 is verify_parity: PASS', run[1181] == 'verify_parity: PASS')
# the snapshot digests and sizes
for path in ['TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean',
             'TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean',
             'scripts/plateau_slide_failure/KernelAudit.lean', 'scripts/plateau_slide_failure/TheoremStatements.lean',
             'scripts/plateau_slide_failure/check_outputs.py',
             'scripts/plateau_slide_failure/expected_theorem_statements.txt',
             'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh']:
    data = open(REPO + path, 'rb').read()
    check('snapshot row for %s' % path, ('`%s` | %s | `%s`' % (path, format(len(data), ','),
                                                                hashlib.sha256(data).hexdigest())) in text)
# control invocation counts per round
for k, folder in ((1, 'controls'), (2, 'controls_2'), (3, 'controls_3')):
    rows = [l for l in open(A + '/' + folder + '/results.txt', encoding='utf-8').read().split('\n')[1:] if ' | exit=' in l]
    print('     round %d invocations: %d' % (k, len(rows)))
check('control counts 31, 45, 49 are in the text', 'three rounds of 31, 45 and 49 invocations' in text)
# times from the run files
start = open(A + '/focused_record_start.txt').read().strip()
end = open(A + '/focused_record_exit.txt').read().split('\n')[1].strip()
check('focused run times 20:59:39 and 20:59:46 match its start/exit files', '20:59:39' in start and '20:59:46' in end)
vstart = open(A + '/verify_parity_start.txt').read().strip()
vend = open(A + '/verify_parity_exit.txt').read().split('\n')[1].strip()
check('verifier times 20:54:04 and 20:57:48 match its start/exit files', '20:54:04' in vstart and '20:57:48' in vend)
# omega counts
grep = open(A + '/final_work/tactic_grep.txt', encoding='utf-8').read()
check('omega counts seven and five', 'count omega: 7;' in grep and 'count omega: 5;' in grep)
print('checks: %d, failed: %d' % (len(ok), ok.count(False)))
