# make_reading_v2.py -- writes A/final/reading_of_session_texts_v2.txt (Phase 6, Part A): the subagent's last reading
# of the session's README and commit message, second versions, as they lie in SP/psf_stage_1/place/. Every quoted
# passage is asserted by this script to stand verbatim in the lines named (line breaks read as single spaces). Counts
# are read from A/final_work/partA_p6_out.txt. Reads only; writes one new file. Starts no process.
import hashlib
import os
import textwrap

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
EVR = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
TEXTS = {'README': SP + '/psf_stage_1/place/' + EVR + 'README.md',
         'commit message': SP + '/psf_stage_1/place/' + EVR + 'process/commit_message.txt'}
OUT = A + '/final/reading_of_session_texts_v2.txt'
raw = {k: open(v, encoding='utf-8').read() for k, v in TEXTS.items()}
assert hashlib.sha256(raw['README'].encode()).hexdigest() == \
    '581082b5fab02df9675e0f1b66df81da70a9a21b3165bb28239e053bed4c7471'
assert hashlib.sha256(raw['commit message'].encode()).hexdigest() == \
    'f8d82a0e64b3465a913c08eea41919680b302c74497aff54bc1cae8daad274e0'


def norm(s):
    return ' '.join(s.split())


def span(kind, a, b):
    return norm(' '.join(raw[kind].split('\n')[a - 1:b]))


F = [
    ('commit message', [(46, 49, "Who made what: the two modules, the driver, the report and the files under subagent/ in "
                                 "the evidence folder are the subagent's; the verbatim record, the evidence README, the "
                                 "files under orchestrator_checks/, nanoda/ and process/ (its inventory excepted) and "
                                 "this message are the orchestrating session's.")], 'minor',
     "The paragraph reads as a division of the commit between the two parties, but 22 files of the evidence folder "
     "after Part B lie in neither part (A/final_work/partA_p6_out.txt): the fourteen outputs of the accepted verifier "
     "and the five files of focused/, written by the verifier and the focused driver in the subagent's runs; the two "
     "captured run outputs beside the evidence README (verify_parity_output.txt, focused_verify_output.txt: the "
     "subagent's, staged outside subagent/); and process/inventory.txt, excepted from the session's part but given to "
     "no one (the subagent makes it at the placement, B5). The README attributes all of them; the commit message "
     "does not. (The subagent's own proposed sentence for finding 15 of its first reading omitted the same files, "
     "though its 'what is wrong' named them: that fault was the subagent's.)",
     "'Who made what: the two modules, the driver, the report, the files under subagent/, the two captured run "
     "outputs beside the evidence README and process/inventory.txt are the subagent's, and the fourteen verifier "
     "outputs and focused/ were written by the accepted verifier and the focused driver in the subagent's runs; the "
     "verbatim record, the evidence README, the other files under orchestrator_checks/, nanoda/ and process/ and this "
     "message are the orchestrating session's.'"),
    ('README', [(76, 77, "the briefs with what was handed over at each (`briefs/`)")], 'minor',
     "briefs/ holds what was handed over at Phases 4, 5 and 6 (session_figures_phase4.txt, my_failures_to_phase4.txt, "
     "the five Phase 5 inputs, the Phase 6 brief), but not what Phases 1 and 2b handed over: the targets file and its "
     "output, the list of the 329 Lean files and the session's baseline output (Phase 1), and the checker sample and "
     "its first output (Phase 2b) are placed, byte-identical to the handed-over copies, under orchestrator_checks/ "
     "(targets_fixed.lean.txt, targets_fixed_out.txt, lean_files_no_replay.txt, baseline_out.txt, my_checker_sample.py, "
     "my_checker_sample_output_v1.txt; sha256 compared, A/clock.txt entry 'phase6 partA MANIFEST lookups'); the "
     "Phase 1 copy of the commission is not placed as a file (the verbatim record holds the text; "
     "process/extract_commission.py and its rerun output reproduce it).",
     "'the briefs (`briefs/`, with what was handed over at Phases 4 to 6; what Phases 1 and 2b handed over lies, "
     "byte-identical, in `orchestrator_checks/`, and the commission's text is the verbatim record)'"),
]

pa = open(A + '/final_work/partA_p6_out.txt', encoding='utf-8').read().split('\n')


def count_between(start, stop):
    n, on = 0, False
    for l in pa:
        if l.startswith(start):
            on = True
            continue
        if on and l.strip().startswith(stop):
            break
        if on and l.startswith('  line '):
            n += 1
    return n


n_readme = count_between('== README names', 'README names not found')
n_commit = count_between('== commit message path tokens', 'commit names not found')

w = lambda s, ind='   ': textwrap.fill(s, 116, initial_indent=ind, subsequent_indent=ind)
b = lambda s: textwrap.fill('- ' + s, 116, subsequent_indent='  ')
out = ["LAST READING OF THE SESSION'S TWO TEXTS (Phase 6, Part A) -- by the subagent (Claude Opus 5.5), 2026-12-01"]
for k, v in TEXTS.items():
    out.append('%s: %s, sha256 %s, %d lines' % (k, v.replace(SP, 'SP'), hashlib.sha256(raw[k].encode()).hexdigest(),
                                                raw[k].count('\n')))
out.append(w("Read in full as an adversary, with the session's MANIFEST (SP/psf_stage_1/MANIFEST.txt, 192 lines), Part "
             "B of the Phase 6 brief as written (for what is true only once Part B is done), the evidence folder's 19 "
             "existing files, the subagent's logs and the commission's last section. Mechanical checks: "
             "A/final_work/partA_check_p6.py (output partA_p6_out.txt). Every quoted passage below is checked by this "
             "script (A/final_work/make_reading_v2.py) to stand verbatim in the lines named. The attribution line of "
             "the commit message (its line 54) is not reported again: the session keeps it as the programme's "
             "standing formula, and the brief excepts it.", ''))
out.append('')
out.append('FINDINGS')
counts = {}
for i, (kind, quotes, cls, wrong, correct) in enumerate(F, 1):
    counts[(kind, cls)] = counts.get((kind, cls), 0) + 1
    where = '; '.join(('line %d' % a) if a == b_ else ('lines %d-%d' % (a, b_)) for a, b_, _ in quotes)
    out.append('')
    out.append('%d. %s, %s -- %s' % (i, kind, where, cls))
    for a, b_, q in quotes:
        assert norm(q) in span(kind, a, b_), (i, a, b_, q)
        out.append(w('Passage (%s): "%s"' % (('line %d' % a) if a == b_ else ('lines %d-%d' % (a, b_)), q)))
    out.append(w('What is wrong: ' + wrong))
    out.append(w('A correct sentence would say: ' + correct))
out.append('')
out.append('COUNTS: README %d MATERIAL, %d minor; commit message %d MATERIAL, %d minor (the attribution line excepted).'
           % (counts.get(('README', 'MATERIAL'), 0), counts.get(('README', 'minor'), 0),
              counts.get(('commit message', 'MATERIAL'), 0), counts.get(('commit message', 'minor'), 0)))
out.append(w("VERDICT: findings other than the attribution line: %d. By section 2 of the Phase 6 brief the subagent "
             "stops here: nothing is placed." % len(F), ''))
out.append('')
out.append('CHECKED AND FOUND RIGHT')
for s in [
    "The session's staging tree: 192 files, each equal in sha256 and size to its MANIFEST line; no file outside the "
    "MANIFEST and none missing; no source in the subagent's scratch folder; groups README 1, orchestrator_checks/ 47, "
    "process/ 48, nanoda/ 96; process/inventory.txt not in it (the subagent makes it, B5).",
    "Names: every name between backticks in the README (%d occurrences) and every path in the commit message (%d) "
    "resolve to a MANIFEST file, a file Part B adds (the report, process/inventory.txt), a file of the subagent's "
    "stage map kept by Part B, a file of the evidence folder, or an existing repository path; the folder names "
    "briefs/, session_text_versions/, logs/, phase1/, driver_development/, controls/ and runs_of_record/ resolve "
    "under process/ and subagent/, and my_checker_sample*.py, check_*_output.txt and _v3.txt under "
    "orchestrator_checks/." % (n_readme, n_commit),
    "The README's lists: the nine state-check outputs (at launch, after Phases 1, 2, 2b, 2c, 3, 4 and 5, before the "
    "final placement); the three my_diff files; main_text_check_output.txt checks the second version (2,845 words, 290 "
    "lines); the rerun of the search for #eval and #reduce (written 22:21:17) gives the same 89 files (46, 5, 35, 1, "
    "2), none with a matching line, and 0 lines in the four new Lean files; the subagent's own count of the .lean "
    "files in this milestone's folders (names only, pruned at the two directories named TurmiteLean in psf_nanoda) "
    "is exactly those 89; toolchain.txt records the Lean and Lake versions; the briefs of Phases 1 to 6, the "
    "decisions, the first versions and the other process/ files are in the MANIFEST.",
    "Sentences about the subagent's work, against its logs: five messages with two tool calls (BREACH 1, 2 in Phase "
    "1; 4, 5 in Phase 2b; 6 in Phase 5), three commands with relative repository paths (the two of BREACH 3 in Phase "
    "1; BREACH 7 in Phase 5), one Edit before a Read; two compaction notices (the Phase 2 entry, from the harness "
    "reminder after the Phase 1 hand-back; the Phase 5 entry, logged 21:36:05); in Phase 5 exactly two commands name "
    "the two trees, both in text (the compaction log entry and the search pattern over its own logs); the freshness "
    "checks and the comparison files keep their names in Part B. All agree. The README's 'made "
    "process/inventory.txt' becomes true only when B5 is done, which these findings prevent in Phase 6.",
    "The session's adoption of the first reading: findings 1 to 14 and 16 to 20 are in the second versions (finding 5 "
    "through Part B, which makes the README's last sentence true of what is placed); finding 15 is adopted in the "
    "body (with finding 1 above) and not for the line.",
    "A note on Part B, not a finding: B1 leaves open where the subagent's files of Phases 4 to 6 go. The README's "
    "description of subagent/ stays true if the text work goes under subagent/text/ (as B1 says for the scripts that "
    "built and checked the texts) and the preflights, state checks and staging helpers under subagent/logs/ (as B1 "
    "does with the filter script); a separate folder would have to be named in that bullet.",
]:
    out.append(b(s))
out.append('')
out.append('COULD NOT CHECK')
for s in [
    "The session's reading of every driver file in full: its three diffs exist; the reading itself is its own.",
    "'the session's time lines of its record show one compaction record, at 21:34:49 in Phase 5': the session's "
    "record (the subagent's own entry is at 21:36:05).",
    "The contents of nanoda/ and of the session's other check outputs beyond the lines read here; the directory "
    "psf_nanoda/olean/TurmiteLean was not listed.",
    "The comparison of the commit's tree with its parent's: it follows the commit.",
]:
    out.append(b(s))
# second run: the first output is kept, byte for byte, as A/final_work/reading_of_session_texts_v2_draft_a.txt (copied
# and compared by the command that runs this script) before OUT is written again
KEEP = A + '/final_work/reading_of_session_texts_v2_draft_a.txt'
assert os.path.exists(KEEP) and open(KEEP, 'rb').read() == open(OUT, 'rb').read(), 'first output not kept'
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('written:', OUT, '(%d lines);' % len(out), 'counts:', counts, '; names:', n_readme, n_commit)
