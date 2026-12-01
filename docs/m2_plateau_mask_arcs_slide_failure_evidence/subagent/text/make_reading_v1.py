# make_reading_v1.py -- writes A/final/reading_of_session_texts_v1.txt (Phase 5, Task B): the subagent's adversarial
# reading of the session's evidence README and commit message. Every quoted passage is asserted, by this script, to
# stand verbatim in the named lines of its text (line breaks read as single spaces). Counts of names and checks are
# read from the outputs of name_check_p5.py and check_claims_v2.py. Reads only; writes one new file. Starts no process.
import hashlib
import os
import textwrap

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
P5 = SP + '/psf_inputs_phase5'
OUT = A + '/final/reading_of_session_texts_v1.txt'
TEXTS = {'README': P5 + '/evidence_README_v1.md', 'commit message': P5 + '/commit_message_v1.txt'}
raw = {k: open(v, encoding='utf-8').read() for k, v in TEXTS.items()}


def norm(s):
    return ' '.join(s.split())


def span(kind, a, b):
    return norm(' '.join(raw[kind].split('\n')[a - 1:b]))


F = []  # (text, [(a, b, quote)], class, wrong, correct)
F.append(('README', [(32, 35, "It proved nothing in Lean and wrote no other repository file.")], 'MATERIAL',
          "In this sentence and the one before it 'wrote' means 'made' (the session 'wrote the briefs', 'wrote this "
          "README and the commit message'). By the session's own listing, all 176 files it hands over for placement "
          "are its own: this README and 38 files under orchestrator_checks/, 96 under nanoda/ and 41 under process/ "
          "(its scripts, outputs, logs, briefs and the nanoda record), besides the verbatim record it placed. The "
          "sentence is false and contradicts the README's own parts list, which gives orchestrator_checks/ and "
          "nanoda/ as the session's.",
          "It proved nothing in Lean and changed no existing repository file; besides the verbatim record (placed by "
          "it), this README and the commit message, it made every file under orchestrator_checks/, nanoda/ and "
          "process/."))
F.append(('README', [(60, 61, "and the state check after each phase (`check_*_output.txt`)"),
                     (90, 91, "re-hashed all three lists after each phase: unchanged each time")], 'MATERIAL',
          "The session's listing places seven state-check outputs: at launch, after Phases 1, 2, 2b, 2c and 3, and "
          "before the final placement (check_before_final_placement_output.txt, not written yet). None follows "
          "Phase 4, although the session reports a state check after Phase 4 in the Phase 5 brief (section 1), and "
          "none follows Phase 5. 'after each phase' is an exhaustive claim that the files placed do not bear out.",
          "'... and the state checks at launch, after Phases 1, 2, 2b, 2c and 3 and before the final placement "
          "(check_*_output.txt)' and '... re-hashed all three lists at each of these checks: unchanged each time'; "
          "or the listing adds check_after_phase4_output.txt (and one for each later phase) and both sentences stay."))
F.append(('README', [(71, 72, "and `inventory.txt`, the manifest of this folder (sha256, size and path of every other "
                              "file in it)")], 'MATERIAL',
          "Neither the session's listing (176 destinations, 11 of them not written yet) nor the subagent's stage map "
          "(103) holds process/inventory.txt, not even as 'not written yet'. The commission asks for a manifest "
          "('Use fresh paths for the issued prompt, concise proof report, commands, logs and manifest.'). The "
          "subagent's second version names process/inventory.txt too, as R14 asks.",
          "The sentence can stay once the listing carries 'docs/m2_plateau_mask_arcs_slide_failure_evidence/process/"
          "inventory.txt <- ... (not written yet)', generated after every other file of the folder; otherwise the "
          "README must not promise a manifest."))
F.append(('README', [(93, 94, "No file ending in `.lean` in the scratch folders of either party, and none of the four "
                              "new Lean files, holds `#eval` or `#reduce` (`no_eval_check_output.txt`)")], 'MATERIAL',
          "Exhaustive beyond the check. The session's search L covered 89 files: exactly the files ending in .lean in "
          "this milestone's scratch folders outside the nanoda snapshot (the subagent's name-only listing, pruned at "
          "every directory named TurmiteLean, gives L's counts: psf 46, review_psf 5, psf_orch_checks 35, "
          "psf_inputs_open 1, psf_nanoda 2). The snapshot psf_nanoda/snapshot/TurmiteLean holds copies of the 185 "
          "repository modules (one of them a closed module) that L did not search; and the scratch area holds "
          "folders under other prefixes (fsp, iif, kie, nfa, pts, vrc and their review_ folders) with 729 further "
          "files ending in .lean outside directories named TurmiteLean (A/final_work/p5_taskb_facts_1.txt).",
          "None of the 89 files ending in .lean in the two parties' scratch folders for this milestone (the copies of "
          "the 185 repository modules in the nanoda snapshot not searched), and none of the four new Lean files, "
          "holds #eval or #reduce (no_eval_check_output.txt)."))
F.append(('README', [(109, 109, "Not in this folder:"),
                     (111, 112, "the names of the author's untracked files (their list's digest is in "
                                "`orchestrator_checks/untracked_list_digest.txt`)")], 'MATERIAL',
          "False as the maps stand. The subagent's stage map places subagent/runs_of_record/p3_untracked_check.txt "
          "(A/p3_untracked_check.txt: 1,514 lines, each an untracked file's path followed by ': OK'), and fifteen of "
          "its staged preflight and status files name the author's 17 top-level untracked entries (backups/ and the "
          "sixteen docs/postrelease_* entries, some of them files; A/final_work/check_claims_v2_final_out.txt, Part "
          "3). The session's own state-check output at launch names none of them (no line with 'postrelease'). The "
          "README states the session's practice; the fault is in the subagent's Phase 4 staging.",
          "The sentence is true only if the subagent's staging leaves out p3_untracked_check.txt (a count line in "
          "its place) and stages its status and preflight files with the author's entries replaced by a count (the "
          "subagent's proposal); otherwise the README must say that subagent/ holds these names."))
F.append(('README', [(29, 30, "ran the builds, the driver's development runs and controls")], 'minor',
          "'the builds' reads as all builds; the session also built: its fresh serial build of the 185-module "
          "snapshot (D1) and three lean/lake commands of its own (P: the targets run, the conformance run, the "
          "comparison of compiled module files).",
          "'... ran the module builds and the repository build, the driver's development runs and controls, ...'."))
F.append(('README', [(40, 41, "are the outputs of the ONE run of the accepted verifier into this folder when it did "
                              "not yet exist")], 'minor',
          "Freshness is asserted without its evidence, although the review that the verbatim record quotes requires "
          "'genuinely fresh evidence locations' (the verifier's own test can be blind). The evidence is the "
          "subagent's three checks before the run, staged as subagent/runs_of_record/p3_fresh_1.txt to "
          "p3_fresh_3.txt.",
          "'... into this folder when it did not yet exist (the subagent's checks before the run: "
          "subagent/runs_of_record/p3_fresh_1.txt to p3_fresh_3.txt) ...'."))
F.append(('README', [(53, 54, "only `propext`, `Classical.choice` and `Quot.sound` occur as dependencies")], 'minor',
          "These three are the axiom dependencies (the commission's word); the 18 theorems depend on many inherited "
          "constants.",
          "'only propext, Classical.choice and Quot.sound occur as axiom dependencies'."))
F.append(('README', [(85, 86, "the session's own sample found that it accepted an extra public record named under a "
                              "target and a text naming another constant than its identity")], 'minor',
          "The same sample (E1) also found four source-scan cases accepted (T1, T2, T4, T5); the sentence names two "
          "of the six faults.",
          "'... accepted an extra public record named under a target, a text naming another constant than its "
          "identity, and four source-scan cases; ...'."))
F.append(('README', [(93, 93, "**No stage evaluation.**")], 'minor',
          "The item's support is the search for #eval and #reduce only. That the two modules use no decide, rfl or "
          "simp and that their twelve omega calls prove index arithmetic (the report, 7 f; the subagent's "
          "tactic_grep.txt) is not said, though such tactics could also evaluate a concrete stage.",
          "Add: 'The two modules use no decide, rfl or simp; their omega calls prove index arithmetic (the report, "
          "section 7 f).'"))
F.append(('README', [(26, 26, "the record's header quotes that message and three lines of the review")], 'minor',
          "The header (read in Phase 5, lines 1 to 15) quotes the review's lines 3 and 4, the beginning of its line "
          "6, and also one sentence of its section 'Known limitation and its scope' ('Prompt B retains the "
          "requirement of genuinely fresh evidence locations.').",
          "'the record's header quotes that message, three lines of the review and one sentence of its section on "
          "the known limitation'."))
F.append(('README', [(74, 74, "## What the checks show, and their limits")], 'minor',
          "No build is reported anywhere in the README, although the commission asks to 'Build the new modules "
          "explicitly and run the repository build with the pinned toolchain': neither the subagent's module builds "
          "and repository build (exit 0, 'Build completed successfully (35 jobs).', 20:23:27) nor the verifier's own "
          "closing build before PASS (M).",
          "An item: 'Builds. The subagent built the two modules and ran the repository build (exit 0, 35 jobs); the "
          "accepted verifier's run ends with the same build before PASS.'"))
F.append(('README', [(74, 74, "## What the checks show, and their limits")], 'minor',
          "The README says nothing of the commission's 'Keep Turmites and vant-hunts read-only.', though the "
          "evidence (N) is in the folder (process/orchestrator_transcript_audits.txt, "
          "orchestrator_checks/session_commands_check_output.txt); the session rated the same silence MATERIAL in "
          "the report (R2).",
          "One sentence: 'The session's script audits count no Bash command of the subagent naming either tree, and "
          "its command check none of its own (N).'"))
F.append(('README', [(37, 37, "## The parts of this folder")], 'minor',
          "The parts list has no entry for subagent/, the folder of 101 of the evidence files (SUBFOLDERS); 'Who did "
          "what' says only that the subagent's files are under subagent/.",
          "A bullet: 'subagent/ holds the subagent's logs and its files by phase (SUBFOLDERS).'"))
F.append(('commit message', [(45, 45, "Attribution: Written by a Claude Opus 5.5 subagent at max effort under a brief "
                                      "from, and reviewed by, the orchestrating Claude Fable 5.2 session.")], 'MATERIAL',
          "Misattributed. Of the commit's paths the subagent wrote the two modules, the five driver files, the "
          "report, the 101 files under subagent/ and the two captured run outputs (and its two runs wrote the 19 run "
          "outputs); the session wrote the verbatim record, the evidence README, the 175 files under "
          "orchestrator_checks/, nanoda/ and process/ (its listing) and this message. There were briefs for Phases "
          "1, 2, 2b, 2c, 3, 4 and 5, not one.",
          "'The modules, the driver, the report and the files under subagent/ were written by a Claude Opus 5.5 "
          "subagent at max effort under briefs from the orchestrating Claude Fable 5.2 session, which wrote the "
          "verbatim record, the evidence README, its own checks and records (orchestrator_checks/, nanoda/, process/) "
          "and this message, and reviewed the subagent's work.'"))
F.append(('commit message', [(14, 15, "The report's F1 is the private helper companion_history_label.")], 'minor',
          "Two reports are named in this message (line 3, docs/m2_verifier_repair_terminal_contact_report.md; line "
          "31, docs/m2_plateau_mask_arcs_slide_failure_report.md); F1 belongs to the first (section B9, argued in "
          "B3), so 'The report's F1' can be read as the new report's.",
          "'B9's F1 is the private helper companion_history_label.'"))
F.append(('commit message', [(17, 18, "two_step_slide_fails_iff_of_lt (F3, ordered: takes u < v, no ρ in its "
                                      "statement)")], 'minor',
          "The commission: the ordered theorem 'exposes no ρ or FirstSinglePass assumption in its public statement'; "
          "the message names only ρ. F3's other hypotheses (odd u and v, BlankReturnDataEq u v) are not stated for "
          "F3, though the commission's last section asks for the public theorem names 'and exact hypotheses'.",
          "'For odd u, v with BlankReturnDataEq u v: two_step_slide_fails_iff (F3, order-free: takes FirstSinglePass "
          "u v ρ) and two_step_slide_fails_iff_of_lt (F3, ordered: takes u < v; no ρ and no FirstSinglePass in its "
          "statement).'"))
F.append(('commit message', [(33, 34, "dependencies within propext, Classical.choice, Quot.sound")], 'minor',
          "As in the README (finding 8): these are the axiom dependencies.",
          "'axiom dependencies within propext, Classical.choice, Quot.sound'."))
F.append(('commit message', [(30, 30, "Verification recorded in docs/m2_plateau_mask_arcs_slide_failure_evidence/ "
                                      "and")], 'minor',
          "The list reports no build, though the commission asks for the module builds and the repository build with "
          "the pinned toolchain (the subagent's builds, exit 0; its repository build, 35 jobs, 20:23:27; the "
          "verifier's closing build before PASS).",
          "Add: '- builds: the two modules and the repository build with the pinned Lean 4.34.1, exit 0 (35 jobs);'."))
F.append(('commit message', [(5, 6, "Additions only: no existing file is changed."),
                             (40, 40, "were unchanged at every state check before this commit")], 'minor',
          "Both rest on the state checks before the commit. The commission's comparison of inherited paths with the "
          "parent tree, blob by blob, can only follow the commit; the message does not say so (the README does, item "
          "3), though the commission's last section says 'Disclose any unverified claim.'",
          "Add to the preservation line: '; the comparison of the commit's tree with its parent's, blob by blob, "
          "follows the commit and is reported to the author'."))

# subfolders of subagent/ in the subagent's stage map (for finding 14)
stage = [l.split('\t')[0] for l in open(A + '/stage_map_1.tsv', encoding='utf-8').read().split('\n') if l.strip()]
EVREL = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
subs = sorted({d[len(EVREL + 'subagent/'):].split('/')[0] + '/' for d in stage
               if d.startswith(EVREL + 'subagent/') and '/' in d[len(EVREL + 'subagent/'):]})
n_sub = sum(1 for d in stage if d.startswith(EVREL + 'subagent/'))
assert n_sub == 101, n_sub
SUBFOLDERS = ', '.join(subs)

# finding 1 says that all 176 files of the session's listing are the session's own: no source may lie in the
# subagent's scratch folder (SP/psf/) and the four groups must add up to 176
lst = [l for l in open(P5 + '/session_staging_listing.txt', encoding='utf-8').read().split('\n') if '  <-  ' in l]
srcs = [l.split('  <-  ', 1)[1].strip() for l in lst]
dsts = [l.split('  <-  ', 1)[0].strip() for l in lst]
assert len(lst) == 176 and not any(s.startswith(('SP/psf/', A)) for s in srcs), 'a listing source in SP/psf/'
groups = [sum(d.startswith(EVREL + g) for d in dsts) for g in ('orchestrator_checks/', 'nanoda/', 'process/')]
assert groups == [38, 96, 41] and dsts.count(EVREL + 'README.md') == 1, groups

# counts read from the outputs of the two check scripts
nc = open(A + '/final_work/name_check_p5_out.txt', encoding='utf-8').read().split('\n')
sections, cur = {}, None
for l in nc:
    if l.startswith('== '):
        cur = l
        sections[cur] = 0
    elif cur and l.startswith('  line '):
        sections[cur] += 1
n_readme = sections['== README (P5/evidence_README_v1.md)']
n_commit = sections['== commit message (P5/commit_message_v1.txt)']
cc = open(A + '/final_work/check_claims_v2_final_out.txt', encoding='utf-8').read()
part2 = cc.split('== Part 2')[1].split('== Part 3')[0]
n_part2 = sum(1 for l in part2.split('\n') if l.startswith('OK   '))
assert 'FAIL' not in part2

out = []
w = lambda s, ind='   ': textwrap.fill(s, 116, initial_indent=ind, subsequent_indent=ind)
out.append("READING OF THE SESSION'S TWO TEXTS (Phase 5, Task B) -- by the subagent (Claude Opus 5.5), 2026-12-01")
for k, v in TEXTS.items():
    out.append('%s: %s, sha256 %s, %d lines (wc -l)' % (k, v.replace(SP, 'SP'), hashlib.sha256(raw[k].encode('utf-8'))
                                                         .hexdigest(), raw[k].count('\n')))
out.append(w("Line numbers are each file's own (as the Read tool numbers them). Every passage below is checked by "
             "this script (A/final_work/make_reading_v1.py) to stand verbatim in the lines named (line breaks read "
             "as single spaces). Maps: the session's listing P5/session_staging_listing.txt (176 destinations, 11 "
             "'not written yet') and the subagent's stage map A/stage_map_1.tsv (103 destinations); no destination "
             "is in both. Classes as the session's review defines them: MATERIAL = false, exhaustive without a "
             "check, or missing where the commission asks for it; minor = wording or incomplete support. Not "
             "repeated (known to the session): the README's breach counts cover Phases 1 to 4 only; process/ will "
             "also hold the session's reading and decisions; the commit message's placeholders [N] and [TOTAL].", ''))
out.append('')
out.append('FINDINGS')
counts = {}
for i, (kind, quotes, cls, wrong, correct) in enumerate(F, 1):
    wrong = wrong.replace('SUBFOLDERS', SUBFOLDERS)
    correct = correct.replace('SUBFOLDERS', SUBFOLDERS)
    counts[(kind, cls)] = counts.get((kind, cls), 0) + 1
    where = '; '.join(('line %d' % a) if a == b else ('lines %d-%d' % (a, b)) for a, b, _ in quotes)
    out.append('')
    out.append('%d. %s, %s -- %s' % (i, kind, where, cls))
    for a, b, q in quotes:
        assert norm(q) in span(kind, a, b), (i, a, b, q)
        out.append(w('Passage (%s): "%s"' % (('line %d' % a) if a == b else ('lines %d-%d' % (a, b)), q)))
    out.append(w('What is wrong: ' + wrong))
    out.append(w('A correct sentence would say: ' + correct))
out.append('')
out.append('COUNTS: README %d MATERIAL, %d minor; commit message %d MATERIAL, %d minor.'
           % (counts.get(('README', 'MATERIAL'), 0), counts.get(('README', 'minor'), 0),
              counts.get(('commit message', 'MATERIAL'), 0), counts.get(('commit message', 'minor'), 0)))
out.append('')
out.append('CHECKED AND FOUND RIGHT')
for s in [
    "Names: every name between backticks in the README (%d occurrences) and every path in the commit message (%d), "
    "against both maps by script (A/final_work/name_check_p5.py, output name_check_p5_out.txt). Each resolves to a "
    "listed destination (exactly, as a suffix or through a pattern), to a folder holding listed destinations, to a "
    "file of the evidence folder already written by the two runs of record (the fourteen outputs, focused/ and its "
    "five files: existence checked, p5_taskb_facts_2.txt) or to an existing repository path -- except inventory.txt "
    "(finding 3) and docs/m2_plateau_mask_arcs_slide_failure_report.md, which neither map carries yet: its "
    "placement from A/final is planned (Phase 4 brief, lines 26-27; A/stage_1/left_out.txt), so no finding. "
    "briefs/ is process/briefs/ and _v3.txt is my_checker_sample_output_v3.txt (both listed)." % (n_readme, n_commit),
    "Numbers, by script (A/final_work/check_claims_v2.py, Part 2: %d checks OK): the verifier run 20:54:04 to "
    "20:57:48 and the focused run 20:59:39 to 20:59:46 (the subagent's start and exit files); 18 = 3 + 3 + 12, "
    "MaskArcs 11, SlideFailure 7 (the focused run output); 3521 (D3); 8,136, 108, 7,452 and 1,514 (A3); the "
    "fourteen = six pairs + toolchain + identities (the subagent's p3_fourteen_2.txt); the README's quoted "
    "inventory line equals line 1166 of the captured output (its code span breaks across two lines)." % n_part2,
    "Sentences about the subagent's work, against its logs: one agent for the milestone, briefed phase by phase "
    "(its two compactions are logged in conduct.txt, each followed by re-reading the rules); it wrote the two "
    "modules, the five driver files and the report; it ran its builds (finding 6 is on the wording), the "
    "development runs and controls, the one verifier run and the run of record (steps_log.txt, clock.txt); its "
    "files are under subagent/ (101 destinations of its stage map), with verify_parity_output.txt and "
    "focused_verify_output.txt beside the README; its own comparison of the fourteen is under subagent/ "
    "(runs_of_record/p3_fourteen_2.txt, p3_run_vs_old.txt); the refusal, the stop, no retry and Phase 1 steps 4 to "
    "6 (conduct.txt, Phase 1; SF I); four messages with two tool calls, two commands with relative repository paths "
    "and one Edit before a Read (conduct.txt BREACH 1 to 5; failures.txt, Phase 2b). All agree with the logs for "
    "Phases 1 to 4 (the README's counts stop there, as the session knows).",
    "'Not in this folder: ... the tampered copies of the controls and samples' is true for the subagent's part: its "
    "stage map stages only the control folders' inputs, results and listings (A/stage_1/left_out.txt).",
    "The verbatim record's header (lines 1 to 15, read in Phase 5) quotes the author's message of 19:27:57.773Z in "
    "full and the review's lines 3, 4 and 6 (see finding 11 for the count). The README's account of W9 and W11 "
    "agrees with scripts/plateau_slide_failure/check_outputs.py (lines 67 to 82). Consistent with B1: the targets "
    "file is dated 19:32 and the first brief 19:35 in the subagent's preflight listing.",
]:
    out.append(w('- ' + s, '').replace('\n', '\n  '))
out.append('')
out.append("COULD NOT CHECK (sentences about the session's own conduct; the source the subagent would want)")
for s in [
    "README lines 32-34: that the session read every file of the driver, the first version in full and each later "
    "change as a diff against the kept earlier version -- no figure (A to P) or listed file records it; C4 covers "
    "the two modules only.",
    "README lines 55-58, commit lines 35-36: the nanoda results (D1 to D6) -- the subagent has the figures, not the "
    "nanoda/ files.",
    "README lines 59-67 and 76-95: the session's own checks (C1 to C5, E1 to E3, F1, F2, G, L, P) -- figures only; "
    "several outputs are 'not written yet'. For L, the subagent confirmed only the per-folder counts by name and "
    "the content of its own 46 files, not the session's 43.",
    "README lines 104-107: the counts of the session's script audits (H, N) and its failure list -- figures; "
    "process/orchestrator_transcript_audits.txt and process/my_failures.txt are 'not written yet'.",
    "README lines 25-27: that the quoted author's message is what the author sent -- the session's extraction from "
    "its own record, which the subagent cannot open.",
    "Commit line 45, 'reviewed by': the session's reviews of the driver files -- not seen (its review of the "
    "report's first version is in P5).",
]:
    out.append(w('- ' + s, '').replace('\n', '\n  '))
out.append('')
out.append("DEFECTS OF THE SUBAGENT'S OWN FOUND BY THIS READING (for the placement phase; nothing changed in Phase 5)")
for s in [
    "Its stage map places subagent/runs_of_record/p3_untracked_check.txt (all 1,514 untracked file names) and "
    "fifteen preflight and status files that name the author's 17 top-level untracked entries (finding 5). "
    "Proposal: leave out p3_untracked_check.txt and stage a count line instead; stage the status and preflight "
    "files with the author's entries replaced by a count; the session decides.",
    "Its stage map does not yet carry the report (planned) and holds Phase 4 copies of its logs; both are "
    "refreshed at the next staging.",
    "Its second version names process/inventory.txt (R14), which neither map carries (finding 3).",
]:
    out.append(w('- ' + s, '').replace('\n', '\n  '))
# second run: the first output is kept, byte for byte, as A/final_work/reading_of_session_texts_v1_draft_a.txt
# (copied and compared by the command that runs this script) before OUT is written again
KEEP = A + '/final_work/reading_of_session_texts_v1_draft_a.txt'
assert os.path.exists(KEEP) and open(KEEP, 'rb').read() == open(OUT, 'rb').read(), 'first output not kept'
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('written:', OUT, '(%d lines);' % len(out), 'counts:', counts, '; names:', n_readme, n_commit, '; part 2 OK:', n_part2,
      '; subagent/ subfolders:', SUBFOLDERS)
