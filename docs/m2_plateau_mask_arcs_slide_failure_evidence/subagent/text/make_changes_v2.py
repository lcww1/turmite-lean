# make_changes_v2.py -- writes A/final/changes_v1_to_v2.txt: for each session finding R1-R15 and for every other
# change, the passage of the first version and of the second, copied by script from the two files (paragraph = the
# block of non-blank lines around the anchor; the table row alone for R6; section 8 to the end for R14), with the
# subagent's note. Reads A/final/main_text_v1.md and A/final/main_text_v2.md; writes one new file. Starts no process.
import hashlib
import os
import textwrap

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
OUT = A + '/final/changes_v1_to_v2.txt'
f1 = open(A + '/final/main_text_v1.md', encoding='utf-8').read()
f2 = open(A + '/final/main_text_v2.md', encoding='utf-8').read()
L1, L2 = f1.split('\n'), f2.split('\n')


def passage(lines, anchor, mode):
    hits = [i for i, l in enumerate(lines) if anchor in l]
    assert len(hits) == 1, (anchor, len(hits))
    i = hits[0]
    if mode == 'line':
        a = b = i
    elif mode == 'section':
        a, b = i, len(lines) - 1
        while b > a and not lines[b].strip():
            b -= 1
    else:
        a = i
        while a > 0 and lines[a - 1].strip() and not lines[a - 1].startswith(('#', '```')):
            a -= 1
        b = i
        while b + 1 < len(lines) and lines[b + 1].strip() and not lines[b + 1].startswith(('#', '```')):
            b += 1
    return a + 1, b + 1, '\n'.join(lines[a:b + 1])


ITEMS = [
    ('R5 (minor, header) -- done as stated', 'Claude Fable 5.2) orchestrated', 'Claude Fable 5.2) orchestrated', 'para',
     "The header now says that the bracketed items A1 to K are the session's figures in "
     "process/briefs/session_figures_phase4.txt of the evidence folder and that L to P are in "
     "process/briefs/phase5/session_review_of_main_text_v1.txt; both are destinations of the session's listing "
     "(A/final_work/name_check_p5_out.txt)."),
    ('R6 (minor, 4) -- done as stated, at the first use of delta, which is now the section 3 table',
     '| F2 | `returnMask_arcs_before_firstSinglePass`', '| F2 | `returnMask_arcs_before_firstSinglePass`', 'line',
     "The table's F2 conclusion introduces delta and uses it for both differences ('the difference is 1' became "
     "'delta is 1'); section 4 uses delta after it."),
    ('Other change (section 3, word limit)', 'The statements as Lean prints them', 'The statements as Lean prints them',
     'para', "'with fully qualified names' dropped: the block below shows the qualified names."),
    ('Other changes (section 4, wording and word limit; no claim changed)', 'F2: `field_shadow_upto`',
     'F2: `field_shadow_upto`', 'para',
     "'laps that leave' became 'laps leaving'; 'give the other arc delta = 1' became 'give delta = 1 on the other "
     "arc' (delta is now introduced in the table); 'The module docstrings' became 'The docstrings'."),
    ('R1 (MATERIAL, 5.1) and R7 (minor, 5.1) -- both done as stated', 'The subagent built `MaskArcs` twice',
     'The subagent built `MaskArcs` twice', 'para',
     "R1: 'ran once' is gone. The text gives the subagent's repository build at 20:23:27 (A/lake_build.txt: "
     "'Build completed successfully (35 jobs).' and 'exit=0 Tue Dec 1 20:23:27 UTC 2026'; clock.txt 'phase2 step5 "
     "repository build launch') and the verifier's closing build before PASS (M; line 1181 of "
     "A/verify_parity_run.txt reads 'Build completed successfully (35 jobs).', line 1182 'verify_parity: PASS'). "
     "R7: the line of the subagent's lake env lean --version (A/lean_version.txt, 19:37:15) and "
     "focused/toolchain.txt, which read the same line (A/final_work/check_claims_v2_final_out.txt). Kept from the "
     "first version: 'its log names no PlateauSlideFailure module, and the driver builds the new modules "
     "explicitly' (it says that the repository build does not cover the new modules)."),
    ('R8 (minor, 5.2) -- done as stated; two other changes', 'The session fixed the propositions before the brief',
     'The session fixed the propositions before the brief', 'para',
     "R8: every leading binder explicit, with C2's three binder groups. Other changes: the clause 'where MaskArcs "
     "is imported the targets print Parity.blank, since its closure holds TurmiteLean.Highways.blank (C5)' moved, "
     "shortened, to 7 (c), where the question it answers is raised; the sentence 'W11 pins the signatures to "
     "scripts/plateau_slide_failure/expected_theorem_statements.txt.' was removed (word limit): 5.3 says that this "
     "file holds the signatures W11 pins, and 7 (a) says what W11 pins."),
    ('R9 (minor, 5.3) -- done as stated; one other change', 'traverses every constant whose defining module',
     'traverses every constant whose defining module', 'para',
     "R9: the test is on the defining module's name (prefix TurmiteLean.Highways.PlateauSlideFailure). Other "
     "change: 'holds the pinned signatures' became 'holds the signatures W11 pins' (keeps the link to W11 after "
     "the 5.2 sentence was removed)."),
    ('R15 (minor, 5.3) -- done as stated; one other change', "The subagent's controls (tampered copies, scratch only)",
     "The subagent's controls (tampered copies, scratch only)", 'para',
     "R15: 'and the session ran the final checker itself on the run of record (E2)'. Other change (word limit, "
     "same content per E1): the two statements that the faults were the session's specification's became one "
     "('faults of the session's specification, which the checker implemented as written (E1)'); 'the session's "
     "samples' became 'its samples'."),
    ('R10 (minor, 5.4) -- done as stated; one other change', 'The session ran it, 20:02:51', 'The session ran it, 20:02:51',
     'para',
     "R10: the export's size and sha256 (D3) and the snapshot hashes file with its 185 files (R10's own words; a "
     "destination of the session's listing); the D3 sentence was reordered to carry them. Other change (word "
     "limit, same content per the heading of D): the independence sentence now ends 'but the check is the "
     "session's own, not a third party's'."),
    ('R11 and R12 (minor, 5.5) -- done as stated; one other change', 'The subagent first established freshness',
     'The subagent first established freshness', 'para',
     "R11: the sentence R11 gives, verbatim. R12: 'are byte-identical to'. Other change: '(the subagent: 14 of 14; "
     "the session: 14 of 14 each way, F1)' became '(14 of 14 each way: by the subagent, and by the session, F1)'. "
     "Reason: the subagent's own table A/p3_fourteen_2.txt compares each of the fourteen outputs with the working "
     "tree and with the blob at efe781ad (columns '= working-tree OLD | = blob efe781ad:OLD', fourteen rows "
     "'yes | yes'); the first version understated the subagent's check."),
    ('Other change (5.5, word limit, same content)', 'It is printed by `KernelReference.lean`',
     'It is printed by `KernelReference.lean`', 'para',
     "'before the terminal-sliding signatures and the final checks, and before PASS' became 'before the "
     "terminal-sliding signatures, the final checks and PASS'."),
    ('R13 (minor, 6) -- done as stated; one other change', "The session's three baseline lists",
     "The session's three baseline lists", 'para',
     "R13: the file name of the last recheck, and O (451 of the 7,452 archive files lie under the previous "
     "milestone's evidence folder, which is therefore among the 108 directories). Other change (word limit, same "
     "content): 'it is the session's check after the commit, reported to the author, and cannot be in this report' "
     "became 'the session makes it then and reports it to the author outside this report'."),
    ('R2 (MATERIAL, 6) -- done; a new paragraph', None, 'Keep Turmites and vant-hunts read-only.', 'para',
     "The three statements R2 allows: the subagent's statement for itself, from its logs (its conduct and steps "
     "logs name the two trees only where they record a harness display: A/final_work/p5_verify_1.txt); the "
     "session's script audits of the subagent's record (N, Phases 1, 2, 2b, 2c, 3 and 4, written 'Phases 1 to 4'); "
     "the session's statement for itself (N). Added from the same figures: the harness starts both parties' "
     "shells in a folder of the Turmites tree (N for the session; the first brief's Paths for the subagent), and "
     "the audits find no subagent command without the leading cd (H). If the session reads the last sentence as "
     "beyond R2's 'no more', it can go without loss to the three statements."),
    ('Other change (7 c)', '(c) In Phase 1 the harness refused', '(c) In Phase 1 the harness refused', 'para',
     "The answer to the refused command's question (MaskArcs's import closure holds a second blank, "
     "TurmiteLean.Highways.blank; C2, C5) moved here from 5.2, shortened."),
    ('R3 (MATERIAL, 7 d) -- done as stated; two other changes', "(d) From the subagent's logs",
     "(d) From the subagent's logs", 'para',
     "R3: no count for process/my_failures.txt ('listed in order'); the subagent's counts are 'up to the writing "
     "of this report', and later entries are in subagent/logs/conduct.txt and subagent/logs/failures.txt (both are "
     "destinations of the subagent's stage map; the staged copies are Phase 4 snapshots and are refreshed at the "
     "next staging). Other changes: the echoed-text parenthetical shortened (same content, H); 'a compaction "
     "notice before Phase 2' became 'two compaction notices (before Phase 2, in Phase 5)': the subagent's context "
     "was compacted again in Phase 5 (conduct.txt, entry 2026-12-01T21:36:05Z), before this version was built, "
     "so 'up to the writing of this report' includes it."),
    ('Other change (7 e, precision by party)', '(e) Neither party', '(e) Neither party', 'para',
     "'re-read' became 'audited'. The subagent read the sources of inherited modules it used (steps_log.txt, Phase "
     "1 step 1), so 'neither party re-read the proofs' was inexact for it; neither party audited them (for the "
     "session: C4, K)."),
    ('R4 (MATERIAL, 7 f) -- done, with the scope of L stated as its own folder list gives it; one other change',
     '(f) No stage evaluation', '(f) No stage evaluation', 'para',
     "R4 describes L as covering 'every file ending in .lean under both parties' scratch folders'. The "
     "subagent's name-only listing of the shared scratch area (A/final_work/p5_taskb_facts_1.txt: find, pruned at "
     "every directory named TurmiteLean; no file opened) gives L's per-folder counts for this milestone's folders "
     "exactly (46 + 5 + 35 + 1 + 2 = 89), but the nanoda snapshot's copies of the 185 repository modules "
     "(psf_nanoda/snapshot/TurmiteLean) are not among the 89, and the scratch area also holds other milestones' "
     "folders. The text therefore says 'the 89 files ending in .lean of both parties' scratch folders for this "
     "milestone, the nanoda snapshot aside'. This is the subagent's listing contradicting R4's description of L, "
     "not its logs contradicting the finding; the finding (use L) is applied. The tampered-copies clause names "
     "both parties' copies (L: 'of your controls and of the session's samples'). The subagent's own grep of its "
     "46 files finds none with #eval or #reduce (A/final_work/p5_taskb_facts_2.txt). Other change: 'stage "
     "evaluation of its own (K)' ('of its own': K is the session's statement for itself)."),
    ('R14 (minor, 8) -- done as stated', '## 8. Evidence map', '## 8. Evidence map', 'section',
     "The commands, logs and manifest bullet, and the verifier's usage form with its line 21 attributed to the "
     "session's reading (the subagent has not read that line). process/inventory.txt is in neither map "
     "(A/final_work/name_check_p5_out.txt); it stays because R14 asks for it, and its absence from the session's "
     "listing is a finding of the reading (Task B)."),
]

out = []
sha1 = hashlib.sha256(f1.encode('utf-8')).hexdigest()
sha2 = hashlib.sha256(f2.encode('utf-8')).hexdigest()
out.append('CHANGES FROM THE FIRST TO THE SECOND VERSION OF THE REPORT (Phase 5, by the subagent, Claude Opus 5.5)')
out.append('First version: A/final/main_text_v1.md, sha256 %s, %d words (wc -w), %d lines.'
           % (sha1, len(f1.split()), f1.count('\n')))
out.append('Second version: A/final/main_text_v2.md, sha256 %s, %d words (wc -w), %d lines.'
           % (sha2, len(f2.split()), f2.count('\n')))
out.append(textwrap.fill(
    "Passages are copied by this script (A/final_work/make_changes_v2.py) from the two files; line numbers are each "
    "file's own. The second version was built four times from templates by script (the quoted blocks inserted from "
    "their sources each time); the earlier builds are kept: A/final_work/main_text_v2_draft_a.md (2,897 words, over "
    "the limit), _draft_b.md (2,848), _draft_c.md (2,846); the final build is from main_text_v2d_template.md. "
    "Mechanical checks: A/final_work/check_claims_v2_final_out.txt (62 checks, 0 failed). The full line diff is "
    "A/final_work/diff_v1_v2_final.txt (17 hunks); every hunk falls in one of the passages below.", 116))
for title, a1, a2, mode, note in ITEMS:
    out.append('')
    out.append('== ' + title)
    if a1 is None:
        out.append('Before: (no passage in the first version)')
    else:
        s, e, p = passage(L1, a1, mode)
        out.append('Before (v1 lines %d-%d):' % (s, e))
        out.append(p)
    s, e, p = passage(L2, a2, mode)
    out.append('After (v2 lines %d-%d):' % (s, e))
    out.append(p)
    out.append(textwrap.fill('Note: ' + note, 116))
assert not os.path.exists(OUT), OUT
with open(OUT, 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('written:', OUT, '(%d lines)' % len(out))
