# Brief — M2 verifier repairs and terminal companion contact: Phase 3 (the paper question; YOUR BLIND PASS)

The verifier part is complete and accepted (Phases 1 and 2). My review of Phase 2 (from a copy of your record made
at 14:28:04 GMT on 2026-11-28): 35 tool calls (19 Bash, 8 Edit, 4 Write, 3 Read, the hand-back); every message with
exactly one tool call; no error-flagged result; no git write; no relative repository path; exactly TWO commands that
write into the repository, each alone (14:21:02 the placement, 14:21:49 the one run). My own checks at 14:28:16 GMT:
the placed verifier is my second version (sha256 `c01c5d65…2c8e`); the thirteen outputs are byte-identical to the
baseline's, 13 of 13; 96 records, none private; 36 signature blocks; the run's output ends `verify_parity: PASS`, has
258 `Compiled` lines and equals the previous run's captured output; status 20 entries, nothing staged; 6,953 of the
6,954 baseline hashes hold (the verifier alone differs); the archives and the author's files are unchanged. Your two
WORDING findings on my header line (V2L-1, V2L-2) are right; I do NOT apply them, because the script would then
differ from the one that made the single production run; they go to the author as unapplied findings on my text.

This brief continues the earlier ones: their paths, rules and the commission stay in force, with the changes below. Nothing here authorises a staging, a commit, a
push, a tag or any network use. Git stays READ-ONLY. THE REPOSITORY IS NOT CHANGED IN THIS PHASE: everything you
write goes under `A`.

## What this phase is
The commission's sections 4–6 ask a mathematical question, to be answered ON PAPER: "Does the companion contact
forced at a terminal collision yield an additional obstruction to reachability on the authentic blank trajectory?"
Read those sections again now, in full, and section 7's second paragraph. You make a BLIND PASS: your own analysis,
from the sources, without any note of mine. I have written my own note; it is frozen (sha256 in my record) and you
will see it only AFTER your pass is frozen and I have audited it. Do not look for it: nothing under `SP/review_vrc`
is yours to read (rule 8 below). An inconclusive result, stated exactly, is a valid outcome (the commission: "An
inconclusive audit is a valid outcome."); a conclusion that the sources do not support is not.

## Rule changes for Phase 3
- NO Lean, Lake, verifier, exporter or nanoda run of any kind, in the repository, in your isolated copy or anywhere
  (the commission: "For the paper phase use source reading and symbolic reasoning at variable return indices. No
  stage evaluation anywhere, including scratch probes, #eval, #reduce or an evaluation disguised as a test. No
  simulations, Golly, trajectory enumeration, empirical runs, solver searches, M5 or remote work."). Not even an
  elaboration of a candidate statement: "Leave implementation to a later commission." Your scripts in this phase
  only read, search, count and check quotations.
- Rule 7 holds in full: the six Replay modules stay closed; under `TurmiteLean/Parity` name files one by one, with
  names taken from `OPEN/lean_files_no_replay.txt` (328 files); `TurmiteLean/Highways/` may be read with wildcards.
- Rule 8 for this phase — in `REPO` you may read: every Lean file of `OPEN/lean_files_no_replay.txt`; `AGENTS.md`;
  `docs/m2_plateau_first_contact_report.md` and `docs/m2_plateau_terminal_sliding_report.md` (the commission names
  their sections: §5 of the first, §§3–5 and 8 of the second; read what you need of the rest); the commission's
  record. Nothing else under `docs/` (no evidence folder, no other report), nothing under `SP` outside `A`, `OPEN`,
  `B` and the input folders I name to you. The three manuscripts that `AGENTS.md` names are in the untouchable
  trees: you do not open them; where a Lean docstring cites one, cite the docstring.
- ONE tool call per message. Absolute paths. `python3 -I`. No `cd` but the leading one.

## The task (the commission's sections 4, 5 and 6; its words are the specification, this list is an index to them)
1. PREMISES. For each premise the commission states in sections 4 and 5, find the declaration that states it and
   check the premise against the declaration's exact statement (hypotheses, index ranges, which lap, which field):
   the terminal pair and what `terminal_sliding` gives ("permits zero slides", "Do not assume a predecessor.");
   `original_mask_avoids_K2` at u; what the record at u stores and what its π field reads; the three cases with
   their timestamps (ρ = 3: "+2 is the F1 discrepancy at offset ρ−1"; ρ = 4: "+2 is the π discrepancy at offset
   ρ−2"; ρ ≥ 5: the failed two-step criterion, `shifted_pi_ne` at k = 2, `zero_below` at lap u + 4). Say for each
   whether it holds exactly as the commission words it, and where the declaration says less or more.
2. THE WITNESS, case by case and separately (the commission: "Treat these cases separately before drawing a
   conclusion about all terminal collisions."): unpack `CompanionCell` and `OnCompanion`; name the mask cell x, a
   half-edge there, the attachment site y and the side of y on its other arc; "Record the tiling in which those
   half-edges are connected."; "Determine which arc the companion occupies and what the actual certificates force on
   each arc; membership of the cell alone does not select the δ = 1 arc."; "Justify any identification of x and y or
   of a companion arc and an origin-curve arc."
3. THE TEST: "Test whether the odd-lap companion label at u+2 or the even-lap fossil label at u+3, transported along
   the indicated component, imposes an incompatible requirement on the two actual histories. Use
   Certificate.companion_label, Certificate.fossil_label and the actual label update with their time and parity
   hypotheses." State which hypotheses of those lemmas hold at which stage and for which history, and what follows.
   "If using persistence, prove the particular connectivity statement and its interval. Confinement is one-way."
4. WHICH RECORD SEES THE WITNESS: "Identify exactly which later record sees a proposed witness, in which field, and
   whether anything carries that information back to the record at u or yields a separate actual-history
   contradiction."
5. IF THE LOCAL ARGUMENT STOPS: "test the missing implication against the interval updates on [u,v) or the common
   plateau bounds where they bear on that implication. Focus on the most promising route."
6. VERDICTS (section 6): one per case and one overall; for an exclusion, the family, the independent fact and how
   every witness is handled; for a new necessary condition, its exact statement and what it adds "beyond the
   existing terminal alternatives and bounds"; if the route stops, "the first unsupported implication and why the
   available hypotheses do not establish it". "Distinguish a local configuration consistent with the constraints
   examined from an occurrence on the blank trajectory." "Check for circular use of that conclusion."
7. If a new statement merits formalisation: "its smallest precise formulation and dependencies in prose or
   notation". No Lean file.

Also look, on your own initiative, for declarations ALREADY in the library that speak about a cell in the witness's
situation (a cell untouched by the laps u, u + 1, u + 2, off K2 of u, with an arc on a component attached by lap
u + 2 or u + 3): search the Parity modules' statement headers and docstrings before you conclude that nothing
inherited applies. Report what you searched.

## Form of the pass
- `A/paper_pass1.md`, at most 3,000 words (count by a script; code spans and citations count). Sections: Summary (at
  most 120 words, verdict first); Premises; The witness (three cases); The label test; Records; The missing
  implication and its tests; Verdicts; Candidates for formalisation; What I did not check.
- EVERY mathematical step carries its status: KT (an inherited kernel-checked theorem — name it and cite it), EP (an
  earlier paper deduction — cite the report and its line), NP (a new paper deduction of this pass — give the
  argument in full, every lemma used named), OPEN (not derived). Never write KT for something you only believe is
  in the library: cite the line. The commission: "Label inherited kernel results, earlier paper deductions, new
  paper deductions and open implications accurately."
- Citations as in the earlier reports: a verbatim quotation of the cited source line (or a contiguous part of it) in
  backticks, followed by `[M2:<repository-relative path>:<line>]` (or `<first>-<last>` for a quotation that spans
  consecutive lines, joined by one space). Quotations of the commission: backticks followed by `[C:<line>]`, line
  numbers of `OPEN/commission_vrc.txt`. A checker script of yours (`A/cite_check.py`) verifies every tagged
  quotation against the file and prints the count and every failure; run it and keep its output
  (`A/cite_check_pass1_out.txt`). A statement without a quotation is not thereby wrong, but every declaration you
  rely on is cited at least once with its statement line.
- A hypothesis must cover EACH equality of a chain; say which quantity a "value" is; no blanket claims.
- When the pass is finished: `A/paper_pass1.md` is FROZEN — you do not edit it again; later changes go into a new
  file. Write `A/paper_pass1.sha256`.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: blind pass frozen` or `STOPPED: …`. Then: the verdicts in five lines; the new
deductions (NP) listed by one line each; the first unsupported implication in one sentence; the file's sha256, word
count and citation-check result; which files you read (counts by directory; every file outside `TurmiteLean/` and
`OPEN` by name); every failure, rerun, breach and harness display with its clock reading — count your messages with
more than one tool call and your commands with a relative repository path before you write "none"; what you did not
do.
