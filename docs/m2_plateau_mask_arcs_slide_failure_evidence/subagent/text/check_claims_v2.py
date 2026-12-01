# check_claims_v2.py -- Phase 5. Part 1: mechanical checks of figures in A/final/main_text_v2.md against the files
# they come from (the checks of check_claims_v1.py, now on the second version, plus the figures R1-R15 brought in).
# Part 2: figures and quotations of the session's evidence README and commit message against files (Task B).
# Part 3: which of the subagent's staged files name the author's untracked entries (Task B, README lines 109-112).
# Reads only (A files, P4/P5 inputs, the run of record's files, OPEN/targets_fixed.lean, the seven new repository
# files, lake_build.txt); prints. Starts no process.
import hashlib
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EV = REPO + 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
text = open(A + '/final/main_text_v2.md', encoding='utf-8').read()
v1 = open(A + '/final/main_text_v1.md', encoding='utf-8').read()
sf = open(SP + '/psf_inputs_phase4/session_figures.txt', encoding='utf-8').read()
rev = open(SP + '/psf_inputs_phase5/session_review_of_main_text_v1.txt', encoding='utf-8').read()
readme = open(SP + '/psf_inputs_phase5/evidence_README_v1.md', encoding='utf-8').read()
commit = open(SP + '/psf_inputs_phase5/commit_message_v1.txt', encoding='utf-8').read()
ok = []


def norm(s):
    return ' '.join(s.split())


def check(label, condition):
    ok.append(condition)
    print(('OK   ' if condition else 'FAIL ') + label)


NT, NSF, NREV, NREADME, NCOMMIT = norm(text), norm(sf), norm(rev), norm(readme), norm(commit)

print('== Part 1: A/final/main_text_v2.md')
words = len(text.split())
check('words by whitespace tokens %d <= 2850' % words, words <= 2850)
in_code = False
long_lines = []
for no, line in enumerate(text.split('\n'), 1):
    if line.startswith('```'):
        in_code = not in_code
        continue
    if not in_code and not line.startswith('|') and len(line) > 118:
        long_lines.append(no)
check('no line over 118 characters outside code blocks and tables (%r)' % long_lines, not long_lines)
h1 = [l for l in v1.split('\n') if l.startswith('## ')]
h2 = [l for l in text.split('\n') if l.startswith('## ')]
check('the eight section headings are those of the first version, in order (%d)' % len(h2), h1 == h2 and len(h2) == 8)
targets = open(SP + '/psf_inputs_open/targets_fixed.lean', encoding='utf-8').read()
for row in [l for l in text.split('\n') if l.startswith('| F')]:
    for h in re.findall(r'`([^`]+)`', row.split(' | ')[3]):
        check('hypothesis fragment in targets_fixed.lean: ' + h, h in targets)
statements = open(EV + 'focused/plateau_slide_failure_theorem_statements.txt', encoding='utf-8').read()
check('statements block is the run of record file verbatim', ('```text\n' + statements + '```') in text)
run = open(A + '/verify_parity_run.txt', encoding='utf-8').read().split('\n')
check('line 1166 of the verifier output is quoted verbatim', run[1165] in text and
      run[1165].startswith('Independent kernel inventory:'))
check('verifier output has 1,182 lines', len(run) - 1 == 1182)
check('line 1182 is verify_parity: PASS', run[1181] == 'verify_parity: PASS')
check('R1: line 1181 is the 35-job build and the text cites line 1181',
      run[1180] == 'Build completed successfully (35 jobs).' and 'line 1181 of its output' in text)
lake = open(A + '/lake_build.txt', encoding='utf-8').read()
check('R1: lake_build.txt: the 35-job line, exit=0 at 20:23:27; the text gives both',
      'Build completed successfully (35 jobs).' in lake and 'exit=0' in lake and '20:23:27' in lake
      and 'at 20:23:27: exit 0, "Build completed successfully (35 jobs)."' in NT)
lv = open(A + '/lean_version.txt', encoding='utf-8').read().split('\n')[0]
tc = open(EV + 'focused/toolchain.txt', encoding='utf-8').read().split('\n')[0]
check('R7: lean_version.txt and focused/toolchain.txt read the same line, quoted in the text',
      lv == tc and ('"' + lv + '"') in NT and '19:37:15' in open(A + '/lean_version.txt').read())
for path in ['TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean',
             'TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean',
             'scripts/plateau_slide_failure/KernelAudit.lean', 'scripts/plateau_slide_failure/TheoremStatements.lean',
             'scripts/plateau_slide_failure/check_outputs.py',
             'scripts/plateau_slide_failure/expected_theorem_statements.txt',
             'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh']:
    data = open(REPO + path, 'rb').read()
    check('snapshot row for %s' % path, ('`%s` | %s | `%s`' % (path, format(len(data), ','),
                                                                hashlib.sha256(data).hexdigest())) in text)
counts = []
for folder in ('controls', 'controls_2', 'controls_3'):
    rows = [l for l in open(A + '/' + folder + '/results.txt', encoding='utf-8').read().split('\n')[1:] if ' | exit=' in l]
    counts.append(len(rows))
check('control counts %r are the text\'s 31, 45, 49' % counts,
      counts == [31, 45, 49] and 'three rounds of 31, 45 and 49 invocations' in text)
start = open(A + '/focused_record_start.txt').read().strip()
end = open(A + '/focused_record_exit.txt').read().split('\n')[1].strip()
check('focused run times 20:59:39 and 20:59:46 match its start/exit files', '20:59:39' in start and '20:59:46' in end)
vstart = open(A + '/verify_parity_start.txt').read().strip()
vend = open(A + '/verify_parity_exit.txt').read().split('\n')[1].strip()
check('verifier times 20:54:04 and 20:57:48 match its start/exit files', '20:54:04' in vstart and '20:57:48' in vend)
grep = open(A + '/final_work/tactic_grep.txt', encoding='utf-8').read()
check('omega counts seven and five', 'count omega: 7;' in grep and 'count omega: 5;' in grep)
check('R8: the three binder groups are in C2 and in the text',
      all(g in NSF and g in NT for g in ('`(u v ρ k : Nat) (x : Cell) (s : Side)`', '`(u v ρ : Nat)`', '`(u v : Nat)`')))
check('R10: export size and sha256 are in D3 and in the text',
      all(s in NSF and s in NT for s in ('15,198,073', '7e6dc905eee05f288bd2c5ae6d5a8dfd766e927ef24d572ab8639a7ae8e54e9a')))
check('R10: snapshot.sha256 with 185 files is in the review and in the text',
      '`nanoda/manifests/snapshot.sha256`, 185 files' in NREV and '`nanoda/manifests/snapshot.sha256`, 185 files' in NT)
check('R13: 451 is O\'s count and the text\'s', '451 lie under' in NREV and '451 of them' in NT)
own = open(A + '/final_work/p5_own_lean_names.txt').read().split('\n')
own = [l for l in own if l.strip()]
check('R4: 89 in L and in the text; the subagent\'s own .lean count %d is L\'s 46' % len(own),
      '(89 in all)' in NREV and '89 files ending in' in NT and len(own) == 46 and '46 under your scratch folder' in NREV)
fourteen = [l for l in open(A + '/p3_fourteen_2.txt', encoding='utf-8').read().split('\n')[1:] if l.strip()]
check('5.5: the subagent\'s table has 14 rows, each "yes | yes" (14 of 14 each way)',
      len(fourteen) == 14 and all(l.endswith('| yes | yes') for l in fourteen))
check('5.5: the run output equals the old one byte for byte (p3_run_vs_old.txt)',
      'identical bytes: True' in open(A + '/p3_run_vs_old.txt').read())
conduct = open(A + '/conduct.txt', encoding='utf-8').read()
check('7 d: the conduct log records two compaction notices (before Phase 2; Phase 5)',
      'PHASE 5 -- CONTEXT COMPACTION' in conduct and conduct.lower().count('compaction') >= 2)
check('7 d: four BREACH entries for two-call messages and one for relative paths are in the conduct log',
      all(('BREACH %d' % k) in conduct for k in (1, 2, 3, 4, 5)))
listing = open(SP + '/psf_inputs_phase5/session_staging_listing.txt', encoding='utf-8').read()
stage = open(A + '/stage_map_1.tsv', encoding='utf-8').read()
evrel = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
for name, where in (('process/briefs/session_figures_phase4.txt', listing),
                    ('process/briefs/phase5/session_review_of_main_text_v1.txt', listing),
                    ('orchestrator_checks/check_before_final_placement_output.txt', listing),
                    ('nanoda/manifests/snapshot.sha256', listing), ('process/my_failures.txt', listing),
                    ('process/orchestrator_transcript_audits.txt', listing),
                    ('subagent/logs/steps_log.txt', stage), ('subagent/logs/conduct.txt', stage),
                    ('subagent/logs/failures.txt', stage)):
    check('name in a map: ' + name, (evrel + name + '  <-  ') in where or (evrel + name + '\t') in where)
print('NOTE process/inventory.txt (8; R14) is in the listing: %s; in the stage map: %s'
      % ((evrel + 'process/inventory.txt') in listing, (evrel + 'process/inventory.txt') in stage))

print('== Part 2: the session\'s README and commit message')
quote = re.search(r'`(Independent kernel inventory:[^`]*)`', readme, re.S).group(1)
check('README: the quoted inventory line equals line 1166 (line break in the code span read as a space)',
      norm(quote) == run[1165])
check('README: verifier times 20:54:04 to 20:57:48', '20:54:04 to 20:57:48' in NREADME)
check('README: focused run times 20:59:39 to 20:59:46', '20:59:39 to 20:59:46' in NREADME)
summary = open(A + '/focused_record_run.txt', encoding='utf-8').read()
check('README/commit: 18 = 3 public + 3 private + 12 auxiliaries; MaskArcs 11, SlideFailure 7 (focused run output)',
      all(s in summary for s in ('18', '3 public', '12')) and '`MaskArcs` 11, `SlideFailure` 7' in NREADME)
check('README/commit: 3521 is D3\'s', 'Checked 3521 declarations with no errors' in NSF and
      'Checked 3521 declarations with no errors' in NREADME and 'Checked 3521 declarations with no errors' in NCOMMIT)
check('README: 8,136 / 108 / 7,452 / 1,514 are A3\'s', all(s in NSF for s in ('8,136', '108', '7,452', '1,514'))
      and all(s in NREADME for s in ('(8,136)', '108 evidence', '(7,452)', '1,514')))
check('commit: 8,136 / 7,452 / 1,514', all(s in NCOMMIT for s in ('8,136 tracked', '7,452 archive', '1,514 untracked')))
check('README: six pairs + toolchain + identities = the fourteen names of the subagent\'s table',
      len(fourteen) == 14 and sum(1 for l in fourteen if 'kernel_axiom_audit' in l) == 6
      and sum(1 for l in fourteen if 'theorem_statements' in l) == 6)
print('     listing summary line:', [l for l in listing.split('\n') if l.startswith('#')])

print('== Part 3: the subagent\'s staged sources that name the author\'s untracked entries')
named = []
for line in stage.split('\n'):
    if not line.strip():
        continue
    dest, src = line.split('\t', 1)
    path = A + src[1:] if src.startswith('A/') else None
    if path is None:
        continue
    try:
        body = open(path, encoding='utf-8', errors='replace').read()
    except OSError:
        print('     unreadable: ' + src)
        continue
    n_post = body.count('docs/postrelease_')
    n_back = len(re.findall(r'(^|\s)backups/', body, re.M))
    if n_post or n_back:
        named.append((dest[len(evrel):], src, n_post, n_back))
for dest, src, n_post, n_back in named:
    print('     %-70s <- %-28s docs/postrelease_ x%d, backups/ x%d' % (dest, src, n_post, n_back))
print('     staged files naming them: %d' % len(named))
print('checks: %d, failed: %d' % (len(ok), ok.count(False)))
