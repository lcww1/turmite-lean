# Brief — M2: corrections to the K and anchor E paper — Phase P1 (your correction note from the sources; nothing placed in the repository)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules
1 to 16) stays in force with the changes stated here. This brief is `SP/nsc_inputs_paper/brief_nsc_paper.md`
(read-only). The commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change or
deletion of an existing file, `git add`, a commit, or any network use. Git stays READ-ONLY.

This is part 2 of the commission (its section "2. Correct the component K and anchor E claims on paper"). RE-READ
THAT SECTION AND THE HAND-BACK SECTION IN FULL before you start: its five bullets are the five corrections, its last
paragraph is the corrected verdict. The author's review found the previous report's Part B wrong or incomplete in
these five places; your task is to check each against the sources and write the correction — not to defend the
previous text, and not to go beyond what the sources give.

## Why I show you nothing of mine yet
I have written my own source notes on the five items and frozen them (their digest is in my clock file) before
sending you this brief. You do not see them now; your note is frozen first, then the two are compared. Nothing
under `SP/review_nsc` or any other folder of `SP` except `A`, `OPEN`, `B` and `SP/nsc_inputs_paper` is opened by you.

## Changes to the rules for this phase
- Rule 7 now reads: Lean sources may be READ, named file by named file, from
  `SP/nsc_inputs_paper/lean_files_no_replay.txt` (331 tracked Lean files: all except the six closed modules). The
  six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
  `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
  CLOSED: never Read, cat, grep or otherwise display them; never a wildcard or a directory in a content command over
  `TurmiteLean/` or `TurmiteLean/Parity` (name files one by one, or pass the names of the permitted list to a
  command through `xargs`). `TurmiteLean/Highways/` and its subdirectories may be read and searched with wildcards.
- Rule 8 now reads: under `REPO/docs` you read exactly these files and nothing else, each by its full name, with no
  listing or search of any folder: `m2_focused_archive_guard_component_k_anchor_e_report.md` (the report to
  correct; its Part B is lines 180 to 401; the copy in `OPEN` has the same bytes), the commission's record, and,
  only where a correction needs the earlier wording, the two named files
  `m2_focused_archive_guard_component_k_anchor_e_evidence/paper/blind_pass.md` and
  `m2_focused_archive_guard_component_k_anchor_e_evidence/paper/review_of_session_note.txt`. They are FROZEN: read,
  never changed ("Treat all inherited reports and evidence, including the c03ea00f controls and paper notes, as
  frozen.").
- Rule 9 now reads: NO process of any kind beyond reading, searching, hashing, counting and the text processing of
  your own files. No `lean`, no `lake`, not even a `#check`: the commission, "No stage evaluation anywhere,
  including scratch probes, #eval or #reduce. No trajectory enumeration, simulations, Golly, solver searches,
  empirical research runs, M5 work, new Lean formalisation or Addendum 4." You write no Lean file, not even in
  scratch.
- You write only under `A/paper/` and the log files of `A`.

## What to produce
`A/paper/correction_note_v1.md` — "a fresh correction note keyed to sections B3, B4, B5, B7, B8, B9 and B10" of the
report at `c03ea00f`. At most 2,600 words by your counting script. In this order:
0. **Setting**, in a few lines: (H) retained in full ("ordered odd blank returns u < v, BlankReturnDataEq u v,
   FirstSinglePass u v ρ and failure of the immediate +2 slide"); the selected witness x, the role side s, the other
   side b, the base component K through ⟨x, b⟩; δ = labelDifference u v; status words as in the report (KT, EP, NP,
   OPEN — a paper deduction is never called proved).
1. **The five corrections**, in the commission's order, each under its own heading naming the sections it touches:
   (1) B5/B10, common data; (2) B4/B5, the valid context at x; (3) B9/B10, reflection and CL3; (4) B3/B7, the
   witness at ρ = 4; (5) B8, the history swap. For EACH: the superseded claim — quoted verbatim from the report,
   with its line; the corrected statement; the reason; "the exact source declaration" — the declaration at its line,
   the hypothesis or conjunct that does the work quoted. Answer every clause of the commission's bullet: for (1) the
   domains of the oracles and WHICH premises of `E_recognised` are discharged and which are still needed; for (2)
   the context itself (kind, cell, other side, start), and for each history claimed the domain, the specified role
   side and the off-arc relation IN THE CORRECT TILING, then why recognition at x fails "even with the valid context
   and common oracles" — name the premise that fails — and the scope sentence for another decision cell; for (3)
   the identification of δ, the two conjuncts, and the reclassification of CL3; for (4) what is established, what is
   unproved, and why the missing pass condition "does not supply a reachable non-contact witness"; for (5) what a
   swap argument must show, where u < v and an asymmetric choice of witness enter, and the ρ = 3 example.
2. **A table of the report's sentences that are superseded**: section, line, the sentence's first words, which
   correction supersedes it, and whether the sentence is WRONG, TOO STRONG, or INCOMPLETE. Search Part B for every
   sentence that the five corrections touch — also in B7's verdict and B9's lists — not only the ones the
   commission names.
3. **The corrected verdict**, as the commission words it: the missing implication; no terminal pair excluded; the
   retained conditional paper deductions, each named with the report section that derives it; what is left "for
   the later review decision"; what stays open.
4. **What you could not establish**, and every place where you were unsure of a source.

Citations, machine-checkable, as in the previous milestone: every quotation of a source is a backticked string
followed directly by its tag — `` `quoted text`[M2:<repository-relative path>:<line>] `` for a repository file at
commit `c03ea00f` (the quoted text is found verbatim on that line, or `<line>-<line>` for a span; the report to
correct is cited this way too, by its path under `docs/`), `` `quoted text`[C:<line>] `` for a line of
`OPEN/commission_nsc.txt`. A declaration is cited at the line of its `theorem`/`def`/`structure` keyword. Take
every line number from a display at the moment you write it; I check all tags by script.

`A/paper/correction_claims_v1.txt` — one line per corrected statement and per new paper deduction, numbered, with
its status (KT, NP, OPEN) and the section of the note where it is derived.

## STOP conditions
Rule 12 (a harness refusal). A source says something other than the commission's bullet states: do NOT bend either;
write what the source says, mark the difference at the top of the note, and go on. A chain would need a Lean run to
be believed: do not run it; mark the link OPEN and say what would settle it. A source you need lies outside the
permitted files: say which, do not open it.

## Hand-back P1 (final message; concise)
First line `PHASE P1 COMPLETE: correction note frozen` or `STOPPED: ...`. Then: the two files (lines, words, sha256
— after this you do not change them); each of the five corrections in at most three sentences, with its source
declaration and line; the count of superseded sentences by kind; the corrected verdict in three sentences; any
difference between a source and the commission; the count of tags by kind and your check's result; which Lean
files and which lines of which documents you read; every failure, breach and harness display with its clock
reading taken from a display of your log — count your messages with more than one tool call from your record of
this phase's messages, your commands with a relative repository path and your commands with a second `cd` before
you write "none"; whether your context was compacted; what you did NOT do.
