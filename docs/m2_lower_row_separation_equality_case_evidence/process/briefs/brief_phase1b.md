# Brief — M2: lower-row separation and the equality case v = u + ρ + 2: Phase 1b (text only) — your BLIND first version of the paper corollary and of the two replacement passages

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/lrs_inputs_open/brief_lrs.md`: paths `REPO`, `SP`, `A`, `OPEN`, `B`; rules 1 to 16) stays in force with the
changes stated here. This brief is `P1B/brief_lrs_phase1b.md`, `P1B` = `SP/lrs_inputs_p1b` (read-only). The commission
(`OPEN/commission_lrs.txt`) wins over every brief; tell me where they differ. Nothing here authorises a push, a tag,
an amend, a change of an existing file, a change of the new module, a file under `REPO`, staging, a commit, or any
network use. ONE tool call per message, as before.

## What stands after Phase 1
- **Phase 1 is accepted. The module stands as it is and is now FROZEN**:
  `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`, 164 lines, 12,445 bytes, sha256
  `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df`. I read it in full and found no step I could
  not follow and no hypothesis beyond the fixed ones.
- My own contract check (my file, written at 11:54 GMT, before your module existed; run 12:17:14 to 12:17:18 GMT,
  exit 0, no line with error, warning or sorry): accepted are the two fixed propositions closed by `@name`; the whole
  four-conjunct contract with the cell chosen once; the same at ρ = 4; the same with the two unused hypotheses
  `4 ≤ ρ` and `¬ BlankReturnDataEq (u + 2) (v + 2)`; the boundary rows `c.2 = 0`, `y.2 = -1`; T2; and T2 with T1.
  The printed types of both theorems equal my printed targets, with proof terms printed (no elision mark) and
  plainly; each theorem's dependencies are `propext`, `Classical.choice`, `Quot.sound`.
- My script audit of your record from my launch stamp counts 68 tool calls (Bash 26, Read 30, Write 7, Edit 4 and
  your hand-back call), no message with more than one tool call, no error-flagged result, no command without the
  leading `cd`, none with a second `cd`, no git mutation, no network command, no `rm`, no Python without `-I`, no
  Read under my folders or of a closed module, and two commands whose log text names a repository path in relative
  form (it dates them 11:54:11 and 12:12:06): the breach B1 that you report. From here on write such names in full.
- State by my check at 12:16:50 GMT: 19 status entries (the author's 17, the record, the new directory), nothing
  staged, all 9,510 tracked and 8,797 archive files of the baseline lists unchanged, the author-owned untracked list
  unchanged by count and digest.
- Your points. (1) The generated constant `topRight_cell_not_connected_lower_support._proof_1_1` STAYS: the model
  checker's W9 has the class (c), "a generated auxiliary: an identity that extends the identity of an (a) or (b)
  record by EXACTLY ONE component, a string matching _proof_[0-9]+_[0-9]+, with kind thm" (lines 68 to 70 of
  `scripts/plateau_top_right_cell/check_outputs.py`), and the commission asks for an inventory "including private and
  generated names". No change to the module. (2) "Publish a theorem" against two public theorems: my decision
  stands (T2 answers the commission's sentence "Show how SinglePass supplies some support side at y from its mask
  conjunct."); I report it to the author as my decision. (3) Your corrections of my brief's line numbers for the
  checker's token lists are taken. (4) What the inherited drivers compile and scan rests on my reading, as you say.

## What this phase is
The commission's section 2 asks for a paper corollary ("Derive the following conditional conclusion in the report
only.") and its section 3 for "two replacement passages in the new report". I wrote my own working note on both from
the sources (its file time is 11:57:40 GMT on 2026-12-06, before your Phase 1 hand-back existed). You do not see it.
You now write YOUR first version from the sources alone; afterwards each of us reads the other's text adversarially.
Do not try to guess my text, and do not open, list or search any folder of mine under `SP` (the Phase 1 brief:
"Every other folder under `SP` is mine").

## Rules
Rules 1 to 16 of `OPEN/brief_lrs.md` stay in force, with these changes FOR THIS PHASE:
- Rule 9: you run NO `lake`, NO `lean`, no verifier, no exporter, no nanoda — nothing that compiles or checks. I run
  my own export-and-check of your module during this phase, and there is one build or checker process at a time.
  No Lean probe "to test a step": the corollary is a paper derivation from statements that you READ.
- Rule 11: you create NO file in `REPO` and change none. Your module `TurmiteLean/Highways/PlateauLowerRowSeparation/
  TopRightCell.lean` stays exactly as it is; if you now see something wrong in it, tell me in the hand-back and do
  not touch it.
- Rule 8, the reading list of this phase (each file by its full name; no listing or search of a folder; log each
  file and the lines you read in `A/steps_log.txt`):
  - `OPEN/commission_lrs.txt` (its sections 2 and 3 are this phase; re-read them in full first);
  - `REPO/docs/m2_top_right_first_contact_shared_base_curve_audit.md` (88 lines; "the parent audit"; in full);
  - `REPO/docs/m2_rho_ge_four_audit_corrections_note.md` (78 lines; the commission cites its §1);
  - where a line that you cite sends you there, and only then: `REPO/docs/m2_rho_ge_four_reachability_anchor_audit.md`
    (78 lines), `REPO/docs/m2_plateau_first_contact_report.md` (122 lines),
    `REPO/docs/m2_top_right_cell_first_contact_report.md` (466 lines);
  - any Lean file named in `OPEN/lean_files_no_replay.txt`, by Read (rule 7 unchanged: the six closed modules stay
    closed; one named file per search command);
  - your own files under `A`.
  Nothing inside any `REPO/docs/*_evidence` folder. No other document.
- Rule 2 (ONE tool call per message) and rule 13 (logs, `date -u` by a command) as before.

## What to write: `A/paper_v1.md` (one file; plain Markdown; no hard limit, but aim at 1,800 words or fewer)

### Part A — the corollary (the commission's section 2)
A.1 The hypotheses and the statement. "Fix an admissible pair as above, set r = u + ρ and assume v = r + 2. For this
    same c★, take q★ = ⟨c★, south⟩ and C★ its component in Tᵤ." State the conclusion in the commission's displayed
    form, and say exactly what each symbol is (which cell "this same c★" is; what "component" means in Lean terms).
A.2 The derivation, as numbered steps. For EVERY step give: what it concludes; what it rests on — a Lean declaration
    (its name, the repository path and the line of its first line, read by you NOW, with the hypotheses that the
    statement actually has), or a document (path and line); and its STATUS, one of
      KC  — kernel-checked by the pinned Lean in this milestone (the theorems of your new module only);
      KT  — an existing Lean declaration whose statement you read (say so when it is private; its proof is not
            re-checked by the paper argument);
      EP  — an earlier report's paper deduction (document and line), never called proved;
      NP  — a new paper deduction made here, never called proved.
    The commission's section 2 has four bullets; each sentence of each bullet is an obligation ("Give the source and
    proof status for each subsequent step."; "This uses only existence and the open interval."; "apply
    onGamma_lap_confined in its stated direction"; "Unpack OnCompanion and AttachedAt"; "Cite and justify
    whole-component tile agreement through Tᵣ from claim A (audit lines 57 and 67)"; "Use connected_iff_of_agree to
    transport that connection to Tᵤ"; "Identify δ = 1 on b by component constancy and δ = 0 on the traversed arc";
    "Explain why this gives mask membership and SinglePass at y, and why lower-row separation forces 0 ≤ y.2"; "By
    gap_bound_parity, equality requires even ρ. In particular, ρ = 4 gives v = u + 6. Keep the odd-ρ parity-adjusted
    bound distinct."). Where a step needs an argument that no cited statement gives as it stands (for example a
    lemma stated for another half-edge, another lap or another tiling than the one you need), SAY SO and give the
    argument as NP; do not cite a statement for more than it states.
A.3 What the corollary gives and what it does not, as the commission's last bullet has it: "The conclusion supplies
    some sharing contact at each pair satisfying equality. Existence of an actual pair, sharing for a prescribed
    upper contact, and the general same-side case remain open. The argument supplies no base anchor, terminal-pair
    exclusion or identification c★ = x."
A.4 The hypotheses actually used, step by step (which steps use v = r + 2; which use FirstSinglePass; which rest on
    the paper premise δ(q★) = 1).

### Part B — the two replacement passages (the commission's section 3)
"Quote the affected clauses with parent path and line, then give prose that can replace them while preserving the
attribution of each result." For each of the two:
  (i)   the affected clause or clauses, QUOTED from the parent audit with path and line — cut from the file by a
        command or a script of yours, not retyped;
  (ii)  what in the clause the sources do not support, with the source lines;
  (iii) the replacement prose, written so that it can stand in the parent's place in the parent's own style (its
        status marks and tags), each result keeping its attribution (which statement is a Lean declaration's, which
        is that declaration's PROOF, which is an earlier report's, which is new paper deduction);
  (iv)  a sentence-by-sentence check that the replacement asserts nothing that the sources do not give.
B.1 "Section 2, line 29, “a sweep of y's support arc”" — the commission's first bullet of its section 3, every
    sentence of it.
B.2 "Section 5, lines 71–75, “equivalently, the lap u + ρ passes a cell of C★”" — the second bullet, every sentence
    of it ("Use separate quantifiers in the replacement. State the mirror consequence conditionally at a given
    admissible pair as well.").
The parent audit itself is NOT edited (it is frozen, and the commit is additions-only): the passages will stand in
the new report.

### Constraints on the text
- Never "proved", "shown in Lean" or "kernel-checked" for an EP or NP step. Never a sentence saying or implying that
  a pair with v = u + ρ + 2 exists, that a pair reachable from blank was exhibited or excluded, that sharing holds or
  fails at a pair with v > u + ρ + 2, that c★'s mask membership or its support arc is a Lean result, that anything
  follows for a base anchor, for the terminal ρ ≥ 4 question or for c★ = x.
- A sentence that labels a list ("necessary conditions", "facts used", "open") must fit every item under it.
- Every quotation of the commission or of a document is verbatim. Write a small text-only script
  `A/quote_check_paper_v1.py` that takes your file and reports, for every quoted string that you mark as a
  quotation, whether it occurs in its named source; keep its output as `A/quote_check_paper_v1_out.txt`.
- Every `path:line` you give is checked by displaying that line when you write it (Read, or `/usr/bin/sed -n` on ONE
  named file).
- Statuses are per step, not per paragraph.

## Hand-back 1b
First line: `PHASE 1b COMPLETE: paper_v1.md written; no Lean run; nothing in REPO touched` or `STOPPED: ...`.
Then, briefly: the line count, word count and sha256 of `A/paper_v1.md` (from an output displayed at that moment);
the sources read (path and lines); "Identify any unmet obligation precisely.": every sentence of the commission's
sections 2 and 3 that you could NOT meet as written, and why; every place where you think the commission's text or
the parent audit is wrong or ambiguous; the result line of your quotation check; conduct (tool calls per message,
compactions, breaches, failed commands); your clock's first and last reading of this phase. Do NOT paste the text of
`A/paper_v1.md` into the hand-back: I read the file.
