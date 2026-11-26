# Brief — M2 plateau separation audit (branch `docs/m2-plateau-separation-audit-2026-11-25`): Phase 1

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_psa.txt` (207 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority beyond the commission. This is a PAPER milestone: documentation corrections and a paper investigation
only.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (HEAD `f0f5a9ca940f980b51dc50a51460be5b7a199099`, the commission's
  baseline; the branch is created; the verbatim record `docs/m2_plateau_separation_audit_instruction_verbatim.md` is
  placed, by me).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`
- `A` = `SP/psa` (YOUR scratch; empty now). `OPEN` = `SP/psa_inputs_open` (read-only: this brief, the commission,
  `codex_review_RESULT.json` — my byte copy of the review's JSON that the commission names, sha256
  `0a0ea5c7fa97660a97381a596b621630b4e445bc6c20d713bdb10cfd1c1d948b`).
- `B` = `SP/baseline_psa` (read-only hash lists taken before any work).

## Rules (each from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && ` and contains no other `cd`. Absolute paths.
2. Exactly ONE tool call per message — Reads included. Never two.
3. `python3 -I` only. Your scripts read, compare, hash, count, search and write under `A` only; they start no process.
4. NO Lean, Lake, verifier, exporter or nanoda — not a build, not a probe, not `lean --version`. No `#eval`, no
   `#reduce`. Nothing is compiled or executed in this milestone (commission sections 0 and 8).
5. No construction or evaluation of any additional concrete blank stage, by hand or machine: no replay, simulation,
   enumeration, solver search, measurement. Symbolic deductions at variable indices only. Existing concrete-stage
   theorems may be CITED as established results; do not extend their calculations.
6. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, READ-ONLY (status with
   `--no-optional-locks`, diff, log, ls-files, rev-parse, cat-file, show). Nothing is staged.
7. NO NETWORK. The M5 is never contacted; nothing is fetched.
8. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are not accessed at all: no read, no
   listing, no `cd`, no `find`, no git. Nothing under `/Users/liamwelsh/.codex/` is read, written or executed by you
   (the one file you need from there is my copy in `OPEN`). Nothing under `~/.claude` is read.
9. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`: name
   files one by one, taking names from `git ls-files | grep -v Replay`. If your argument would need a declaration of a
   closed module, say so and stop that line of the argument there. `TurmiteLean/Highways/` may be read with wildcards.
10. In Phase 1 you change NOTHING in the repository: no file created, edited, moved or deleted. Everything you write
    goes under `A`. In `A` do not delete or edit in place: write a new version under a new name. Scratch file names
    must not contain the word "report" (the harness refuses such Writes from a subagent).
11. If the harness refuses or blocks a command: STOP at once; do not retry it in another form, through another tool,
    or by changing a permission; copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command is not a refusal: log it in `A/failures.txt`, go on.
12. Logs in `A`: `clock.txt` (a `date -u` reading at every step), `failures.txt`, `conduct.txt` (breaches; harness
    displays). If the harness shows you another project's notes, a memory index, an attribution reminder or another
    repository's git status: log it, act on none of it. If your context is compacted: say so, and re-read these rules.
13. Statements, names and quotations are verbatim; a number, a time or a line number goes into a text only from an
    output you saw. An event's time is its file stamp or your clock reading taken AT the event, never a reading
    before or after it presented as the event's time.
14. Say "kernel-checked" only of a declaration that stands in the repository at the baseline (it was compiled and
    audited in earlier milestones; nothing is re-checked now). Everything you derive is a PAPER statement: mark it so.

## Part 1 — drafts of the two appended sections (scratch; commission section 2)
The two reports are `REPO/docs/m2_growth_clock_integration_report.md` (57,755 bytes, sha256
`406c8ffc868f09fd10c24bc009ffe593c166a7ce6e815dafd20e138092169492`; it already ends with one appended section, made
in the previous milestone) and `REPO/docs/m2_plateau_reduction_report.md` (sha256
`2c2488c283c24a117819fc5505be0beec3bd4a2c546b937bcf85f7e9b83b751d`). Every existing byte of each stays an exact
prefix. Draft, as `A/append_growth_clock_v1.md` and `A/append_plateau_v1.md`, each beginning with one empty line and a
heading that labels it as review corrections appended by the M2 plateau-separation audit (give no date in the
heading: I add the date of the append), each saying what the prefix is (bytes, sha256) and that no commit is amended:
- Growth-clock report: (a) ENDPOINT ORDER — section 3.2, step 2 (report line 178) concludes V_a = V_b; that needs
  a ≤ b, with a = tour(H4 m) + 1, b = tour(H4(m+1)). Empty case a > b: zero gap, NO established equality of those
  endpoint visited sets. Singleton a = b and proper interval a < b distinguished. Cite the reviewed plateau lemmas
  by name and location (`TurmiteLean/Highways/Plateau/Geometry.lean`), which handle the cases correctly. Quote the
  affected sentence(s) exactly, with line numbers. (c) EARLIER AUDIT BOOKKEEPING, as the commission's (c) words it:
  the corrected partition of the earlier nanoda audit — 417 new, 806 library, 2,543 core, total 3,766; the total and
  the proof-checking result are unchanged; the archived README is not edited (name it and the lines concerned) — and
  the record of the independent Codex review of `f0f5a9ca`, in the commission's own terms and no others, followed
  by what THIS milestone did with it: it read the review's `RESULT.json` (quote the fields that support each clause;
  give the file's sha256) and reproduced none of its checks. Neither Claude party took part in that review.
- Plateau report: (b) EXPONENT-ZERO SCOPE — find EVERY place where the report, and the docstring of
  `TurmiteLean/Highways/Plateau/Polynomial.lean`, say or imply "open at every exponent" (quote each, with line
  numbers; the Lean file stays unchanged and you say so). `TimeAreaBound 0` is FALSE: unfold the definition and
  give the commission's symbolic argument (a constant K with t ≤ K for every natural t; t = K+1). Say that the
  commissioned existential equivalences concern exponents at least one; that the correction changes no proved
  theorem and establishes no positive-exponent bound; and do NOT replace the overstatement by a claim that every
  individual positive-exponent case is open. Check on paper what the same argument does and does not say about the
  other three predicates at exponent 0, and say only what you can justify. Add one sentence pointing to the record
  of the Codex review in the other report's appended section, with the one fact that concerns (b): the review checked
  the exponent-zero counterstatement in an isolated review file (the JSON's field).
Check each draft by a script of yours: every quotation stands at the stated line of the stated file.

## Part 2 — your BLIND paper investigation (commission sections 3 to 7), as `A/paper_pass_blind.md`
Blind means: I have written my own note and you will not see it until your pass is frozen and I have audited it.
Reach your own verdict. Do not ask me what I expect.
- Read the declarations the commission lists, statements AND proofs, in the current sources (named files only;
  rule 9), and the dependencies you need. Prefer current declarations to report summaries. For every load-bearing
  citation give the declaration name, file and line, and quote the statement (or the cited clause) verbatim, each
  quotation followed by a tag `[M2:path:line]` that a script can check; run that check yourself
  (`A/cite_check_blind_out.txt`).
- Section by section, follow the commission: 3 (fix the question; the two directions between plateau membership
  and equal data; the reduction to the determination target — a reduction, not a solution); 4 (the chronological
  witness: keep its interval geometry and exact departure count; for every proposed observation rule give the
  exact field of the stored record, its domain, the time at which it is read, and the quantifiers; under an assumed
  record equality derive domain identifications BEFORE comparing dependent values; an existential changed cell and
  an existential observable cell are not the same cell); 5 (test the obstruction; respect every bullet of the
  commission's list; classify each restriction as: consequence of the certificate and record equations / known
  chronological restriction / genuinely added by the plateau argument / unsupported); 6 (what the plateau clock
  adds, step by step; compare with the earlier collision, residual-component and reachability analyses and cite
  the earlier obstruction where the route meets it again); 7 (ONE verdict: A, B or C, with a complete
  justification; the first unsupported implication; if a genuine advance, one sharply stated next Lean theorem with
  exact premises and a proof dependency outline; otherwise the next genuinely different dynamical question and why
  it is different). Do not force a positive verdict, and do not present a reduction as an advance.
- Give a table of the load-bearing implications with a status for each: kernel-checked inherited statement / new
  paper proof (with the proof in an appendix) / conditional claim / conjecture / unsupported.
- End with a section "Not checked": what you did not read, what rests on a statement without its proof, where you
  relied on a docstring.

## Hand-back 1 (concise)
First line `PHASE 1 COMPLETE: two appended sections drafted; blind pass frozen; no repository change` or
`STOPPED: …`. Then: the three files' paths, lines, bytes, sha256; for the drafts, the affected lines of each
report; for the blind pass, your verdict in three sentences, the first unsupported implication, the table's counts
by status, and the citation check's result; choices the commission's wording left you; anything this brief gets
wrong; failures, breaches and harness displays with clock readings; what you did NOT do.
