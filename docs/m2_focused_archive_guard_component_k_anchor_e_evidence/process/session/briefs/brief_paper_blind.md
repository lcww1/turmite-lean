# Brief — M2: component K and anchor E on paper — Phase P1 (your BLIND pass; nothing placed in the repository)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) stays in force with the changes stated here. This brief is `SP/gka_inputs_paper/brief_gka_paper_blind.md`
(read-only). The commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change or
deletion of an existing file, `git add`, a commit, or any network use. Git stays READ-ONLY.

This is part 2 of the commission (its section "2. Audit the component K obstruction and anchor E on paper"). RE-READ
THAT SECTION AND THE LAST SECTION IN FULL before you start: its four bullets are the proof obligations, its last
paragraph is the form of the answer. The commission: "An inconclusive result with a precise missing implication is a
complete hand-back." Do not aim at a verdict; aim at chains in which every link is cited or marked.

## Why blind
I have written my own note on this audit and frozen it (its digest is in my clock file) before sending you this
brief. You do NOT see it now, and this brief deliberately says nothing about what I found. Your pass is frozen
first; only then are the two compared, so that agreement means something. Do not look for my note: nothing under
`SP/review_gka` or any other folder of `SP` except `A`, `OPEN`, `B` and `SP/gka_inputs_paper` is opened by you.

## Changes to the rules for this phase
- Rule 7 now reads: Lean sources may be READ, named file by named file, from `SP/gka_inputs_paper/lean_files_no_replay.txt`
  (331 tracked Lean files: all except the six closed modules). The six modules
  `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`, `BlankReplayCoverage.lean`,
  `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay CLOSED: never Read, cat, grep
  or otherwise display them; never a wildcard or a directory in a content command over `TurmiteLean/` or
  `TurmiteLean/Parity` (name files one by one). `TurmiteLean/Highways/` and its subdirectories may be read and
  searched with wildcards.
- Rule 8 now reads: under `REPO/docs` you read exactly these files and nothing else:
  `m2_verifier_repair_terminal_contact_report.md` (its Part B, lines 76 to 156: B0 to B9, with B5 and B7 in their
  corrected form — the file as it stands IS the corrected text), `m2_audit_names_guard_identity_anchor_e_report.md`
  (its section 3, lines 86 to 103: what was corrected and why), `m2_plateau_mask_arcs_slide_failure_report.md` (the
  report of the F2/F3 formalisation), the commission's record, and, where a chain needs the earlier paper
  argument, `m2_plateau_terminal_sliding_report.md` and `m2_plateau_first_contact_report.md`. No evidence folder is
  opened, listed or searched.
- Rule 9 now reads: NO process of any kind beyond reading, searching, hashing and counting. No `lean`, no `lake`,
  not even a `#check`: the commission, "The paper phase is source reading and symbolic reasoning only." and "No stage
  evaluation anywhere, including scratch probes, #eval or #reduce. No trajectory enumeration, Golly, simulation,
  empirical runs, solver searches, M5 work or Addendum 4." You write no Lean file, not even in scratch.
- You write only under `A/paper/`.

## What to produce
`A/paper/blind_pass.md` — your audit, complete in itself, in this order (the commission's own order):
1. **Setting.** σ_r, T_r, h_r, δ = labelDifference u v, M = returnMask u v, as the commission defines them; the
   premises valid at the terminal pair and nothing else (`terminal_sliding` allows the pair to be the starting
   collision: no predecessor); the equal base data unfolded into visited-set, rotor-field and stored-record equality,
   each with its declaration.
2. **The witness and K.** The mask witness x, the companion side s "at its stated offset", a side b on the other
   arc, K as the T_u curve through ⟨x, b⟩; F2 at k = 2 for ρ = 3 and at k = 3 for ρ ≥ 4 "with the appropriate
   terminal witness"; the tile transport to base u; δ = 1 on K by admissibility; the identification of K's
   half-edges in T_v from base rotor equality. Write the disputed equality at a NAMED half-edge before you use
   h_u(K) or h_v(K). Distinguish K from the cell mask M and from the full support of δ.
3. **The four obligations**, each under its own heading and with the commission's sub-questions answered one by
   one: locate the witness (ρ = 3, ρ = 4, ρ ≥ 5 apart); test the anchors (the known exclusions, the observation at
   u + 2, the fields available at u and the successor fields terminality denies, x itself, an ARBITRARY decision
   cell z on K possibly outside M, both arcs of z on K, whether the base data force any such cell, context or
   encounter); the exact E premises for each node kind and each history (read `DecisionDomains.lean` and
   `DecisionAnchor.lean` yourself: `node7_E_history`, `node11_E_history`, `ValidContext.E_history`, `E_recognised`
   and what they depend on; quote each hypothesis); which premises actually transfer between the histories (the
   commission names the tools and the traps: the endpoint of `labelDifference_zero_on_gamma`, the STRICT
   pre-contact conditions of the stopped shadow, the mask hypothesis of F2 for a general z, lap u + 3 at ρ = 3,
   some fossil side in each history versus a common side versus recognition in both, distinct role sides or sites,
   base-tiling equality versus persistence to a later tiling).
4. **Verdict by case** (ρ = 3, ρ = 4, ρ ≥ 5): for each "a source-cited chain ending in an obstruction, a strictly
   weaker necessary condition, or the first unsupported implication"; the QUANTIFIERS of every exclusion ("one
   proposed anchor, every E anchor of a given kind, a class of witnesses or a terminal family"); "precisely which
   terminal pairs a successful argument excludes".
5. **Circularity**, tested "against the desired equality, injectivity or determination, and against using the
   unequal successor data as equal". If you present a freely labelled configuration: which constraints it
   satisfies and what remains to establish its reachability from blank.
6. **New deductions and candidate lemmas** (prose statements with explicit hypotheses; no Lean written), each with
   its status. "Retain the corrected B5/B7 conclusion wherever the argument gives no stronger result."
7. **What you could not establish**, and every place where you were unsure of a source.

Status words, as in the earlier report: KT (an inherited kernel-checked theorem: you read its STATEMENT at the cited
line; say where you also read the proof), EP (an earlier paper deduction, with the report line), NP (a new paper
deduction of yours, not kernel-checked), OPEN (not derived). A paper deduction is never called proved.

Citations, machine-checkable: every quotation of a source is a backticked string followed directly by its tag —
`` `quoted text`[M2:<repository-relative path>:<line>] `` for a repository file at commit `b6363a65` (the quoted text
is found verbatim on that line, or `<line>-<line>` for a span), `` `quoted text`[C:<line>] `` for a line of
`OPEN/commission_gka.txt`. A declaration is cited at the line of its `theorem`/`def` keyword. Take every line
number from a display at the moment you write it; I check all tags by script.

`A/paper/blind_claims.txt` — the list of your NP claims, one per line, numbered, each with the section of the pass
where it is derived (for the comparison).

## STOP conditions
Rule 12 (a harness refusal). A chain would need a Lean run, an evaluation or a simulation to be believed: do not
run it; mark the link OPEN and say what would settle it. A source you need lies outside the permitted files: say
which, do not open it.

## Hand-back P1 (final message; concise)
First line `PHASE P1 COMPLETE: blind pass frozen` or `STOPPED: ...`. Then: the two files (lines, words, sha256 —
after this you do not change them); your verdict by case in at most three sentences each; the first unsupported
implication, stated exactly; every exclusion with its quantifier; the count of tags by kind; which Lean files and
which lines of which reports you read; every failure, breach and harness display with its clock reading — count
your messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; whether your context was compacted; what you did NOT do.
