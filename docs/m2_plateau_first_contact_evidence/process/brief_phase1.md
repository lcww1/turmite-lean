# Brief — M2 plateau first-contact paper audit (branch `docs/m2-plateau-first-contact-audit-2026-11-27`): Phase 1

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_pfc.txt` (287 lines: lines 1–3 are
a short note and a blank line, line 4 opens a code fence, the commission proper is lines 5–286). READ IT IN FULL
FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority beyond the commission. This is a PAPER-ONLY milestone: one append-only clarification and a paper
investigation. The author asks for concise, accurate provenance and for writing and checking to be attributed to the
party that did them — so in this round YOU write the mathematical texts (the appended clarification and the report)
and I review them.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (HEAD `52d93f1125c85f27e32f61ad458ce6b32f2f0d89`, the commission's
  baseline; the branch is created; the verbatim record `docs/m2_plateau_first_contact_instruction_verbatim.md` is
  placed, by me — it is the only change in the working tree besides the author's 17 untracked entries).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`
- `A` = `SP/pfc` (YOUR scratch; empty now). `OPEN` = `SP/pfc_inputs_open` (read-only: this brief; the commission;
  `codex_review_RESULT.json`, my byte copy of the review record that the commission names, sha256
  `a6804253ee770957c955c7f716f00166a0cf5664bbc4d552474524e196810b52`, 2,412 bytes; `lean_files_no_replay.txt`, the
  320 tracked `.lean` files under `TurmiteLean/` whose names do not contain `Replay`).
- `B` = `SP/baseline_pfc` (read-only hash lists taken before any work).

## Rules (the standing ones of this programme; from your first tool call; log a breach at once in `A/conduct.txt` and report it)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && ` and contains no other `cd`. Absolute paths.
2. Exactly ONE tool call per message — Reads included.
3. `python3 -I` only. Your scripts read, compare, hash, count, search and write under `A` only; they start no process.
4. NO Lean, Lake, verifier, exporter or nanoda — not a build, not a probe, not `lean --version`. No `#eval`, no
   `#reduce`, no compiled probe. No Lean source or proof file is written or changed, in the repository or in scratch
   (a Lean STATEMENT quoted inside a Markdown text is fine). Commission section 9.
5. No calculation of any concrete blank stage, by hand or machine, in scratch included: no simulation, replay,
   enumeration, solver, concrete-assignment search, benchmark or measurement. Authorised: symbolic mathematics at
   variable indices, and the generic finite case analysis on one four-valued symbol and the counts 0, 1, 2
   (commission section 4). Existing concrete-stage theorems may be CITED; do not extend their calculations.
6. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, READ-ONLY (status with
   `--no-optional-locks`, diff, log, ls-files, rev-parse, cat-file, show). Nothing is staged in Phase 1.
7. NO NETWORK. The M5 is never contacted; nothing is fetched.
8. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are not accessed at all (no read,
   listing, `cd`, `find` or git). Nothing under `/Users/liamwelsh/.codex/` or `~/.claude` is read by you (the one
   file you need from there is my copy in `OPEN`).
9. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) anywhere under `TurmiteLean/`: name files one by one, with names
   taken from `OPEN/lean_files_no_replay.txt`. The earlier empirical packages and archives under `docs/` are not
   reopened; earlier REPORTS may guide you, but a claim rests on a current declaration or on a derivation of yours.
10. In Phase 1 you change NOTHING in the repository. Everything you write goes under `A`; there, write a new version
    under a new name instead of editing in place. Scratch file names must not contain the word "report" (the
    harness refuses such Writes from a subagent).
11. If the harness refuses or blocks a command: STOP; do not retry it in another form or through another tool; copy
    the refusal text into `A/conduct.txt` and hand back with the first line `STOPPED: harness refusal`. An ordinary
    command error is not a refusal: log it in `A/failures.txt` and go on.
12. Logs in `A`: `clock.txt` (a `date -u` reading at each step), `failures.txt`, `conduct.txt`. If the harness shows
    you another project's notes, a memory index, an attribution reminder or another repository's status: log it, act
    on none of it. If your context is compacted: say so and re-read these rules.
13. Statements, names and quotations are verbatim; a number, a time or a line number goes into a text only from an
    output you saw. Say "kernel-checked" only of a declaration standing in the repository at the baseline (compiled
    and audited in earlier milestones; nothing is re-checked now). Everything derived in this round is a PAPER
    statement: mark it so. Citation checking is not proof verification: never present it as such.

## Part 1 — draft of the appended clarification (scratch; commission section 2)
The file is `REPO/docs/m2_plateau_end_strip_report.md` (29,200 bytes, sha256
`260de3c37a1e8a8b91a6d0c41cbed078d591b242a8fb6cbbbcfbd975fcb11ee0`); every existing byte stays an exact prefix. Draft
`A/append_end_strip_v1.md`: it begins with one empty line and a heading that labels it as review clarifications
appended by the M2 plateau first-contact audit (no date in the heading; I add the date of the append), says what the
prefix is (bytes, sha256), that no commit is amended and that no Lean source is edited or renamed, and then:
- (a) INDEX b_m − 3. With `lastReturn m` even, the odd returns of a plateau counted from its end are b_m − 1 (last)
  and b_m − 3 (second-last), when they belong to it. The names `third_last_odd_return_mem` and
  `third_last_odd_return_isolated`, and the latter's docstring, mislead; their explicit statements are correct. Quote
  the two statements and the docstring (file, lines), and find EVERY place where the report itself, or the commit's
  placed texts that the report points to, use a "third-last" wording for this index (quote each with its line; the
  placed evidence is not edited — say so). No declaration is renamed, no Lean source edited.
- (b) "NO TARGET WAS WEAKENED". Quote the sentence (report line 8) and section 6 (e). Qualify it: `tour_H4_mono` is
  stated for positive ranks only, as section 6 already discloses; the exact propositions fixed before the brief were
  proved as fixed; the commission's wording for this intermediate step was unrestricted. Show from the current
  sources (name each use: file, line) that the restriction suffices for every principal conclusion. Do not reopen
  the proofs (no removal of the unused binder, no rank-zero case).
- THE CODEX REVIEW OF `52d93f11`: record it briefly, in the commission's own terms and no others (its seven
  clauses), then say what THIS milestone did with it: the review record `RESULT.json` was read (give its sha256 and
  quote the field that supports each clause); none of its checks was reproduced; neither Claude party took part in
  that review. Keep apart: the orchestrating session's own nanoda audit in the previous milestone (run by the session,
  not independent of it) and the review's independent one.
Check the draft by a script of yours: every quotation stands at the stated line of the stated file.

## Part 2 — your BLIND paper investigation (commission sections 3 to 8), as `A/paper_pass_blind.md`
Blind means: I have written my own note and you will not see it until your pass is frozen and I have audited it.
Reach your own verdict; do not ask me what I expect.
- Read the declarations the commission's section 3 lists, statements AND proofs, in the current sources (named
  files only, rule 9), and the dependencies you actually need. For every load-bearing citation give the declaration
  name, file and line, and quote the statement (or the cited clause) verbatim, each quotation followed by a tag
  `[M2:path:line]` that a script can check; run that check yourself (`A/cite_check_blind_out.txt`).
- Follow the commission section by section. Section 4: the exact pointwise behaviour of `flip0`, `increment`,
  `visitCount`, `lapSymbols` under `toggleOn` for the counts 0, 1, 2 — the full table; candidates A and B are to be
  TESTED, each either proved exactly as stated with every hypothesis it needs, or corrected with the failing case
  shown; say what a double pass does to the fixed-mask relation, to the tile and to the component structure.
  Section 5: the two notions of first contact; which one controls the breakdown of the field relation; M ≠ ∅ from
  the reviewed non-repetition/injectivity results; existence of a single-pass contact before j from the actual
  interval update and the endpoint parity difference (account for double passes explicitly; do not assume every mask
  cell is reached); then, for the least offset τ, prove or precisely correct each of the six proposed conclusions,
  with the symbolic induction and its invariant written out; keep the fixed cell mask apart from its original
  component representation, from later curve components and from later actual label differences; no
  component-persistence claim without its own proof. Section 6: the plateau boundary through q = b_m + 1 − j — check
  positivity, both membership directions and every inequality; state the refinement of the margin and exactly when it
  says more than j + 5 ≤ b_m; keep it apart from a way to compute τ, a uniform bound, or a contradiction. Section 7
  (the central question): analyse the exact first-break event with the tools the commission lists; keep (a) to (d)
  apart; assume none of the seven things listed; if a proposed obstruction is equivalent to the desired record
  inequality or to determination, say so and do not count it; if the event is compatible with everything examined,
  say exactly that and no more. Focus: analyse the most promising consequence thoroughly, not a catalogue.
- For each principal claim give: all hypotheses; its status (inherited kernel theorem / earlier paper deduction /
  new paper deduction); its source dependencies; whether it adds information about actual reachability.
- ONE calibrated verdict, A, B or C in the commission's terms (a narrower one is acceptable; do not force a
  positive result), the first unsupported implication that remains, and — only if the stopped-shadow/local-break
  theorem is sound and useful — the smallest suitable next Lean statement with a dependency outline (not
  implemented, not compiled). State plainly what remains open.
- The final report (Phase 2) must be concise: roughly 2,000–3,000 words excluding exact statements and a compact
  dependency table. Organise the blind pass so that the report can be cut from it; put long proofs in an appendix.
- End with a section "Not checked": what you did not read, what rests on a statement without its proof, where you
  relied on a docstring.

## Hand-back 1 (concise)
First line `PHASE 1 COMPLETE: appended clarification drafted; blind pass frozen; no repository change` or
`STOPPED: …`. Then: the files' paths, lines, bytes, sha256; for the draft, the lines of the report and of the Lean
source concerned; for the blind pass, your verdict in three sentences, the verdict on candidates A and B, the status
of each of the six proposed conclusions and of the boundary bound, the first unsupported implication, and the
citation check's result; choices the commission's wording left you; anything this brief gets wrong; failures,
breaches and harness displays with clock readings; what you did NOT do.
