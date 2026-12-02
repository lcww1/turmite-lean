# Brief — M2: component K and anchor E — Phase P2 (your adversarial reading of my note; the comparison; the report, in scratch)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. Phase P1 is accepted: your blind
pass is frozen and I have read it in full. The first brief (paths, rules 1 to 16) and the P1 brief (its changed
rules 7, 8 and 9) stay in force with the changes stated here. This brief is `SP/gka_inputs_p2/brief_gka_p2.md`
(read-only). The commission wins over every brief. Nothing here authorises a staging, a commit, a push, a tag, an
amend or any network use. Git stays READ-ONLY. THE REPOSITORY IS NOT CHANGED IN THIS PHASE. No Lean, no Lake, no
verifier, no evaluation (the P1 rule stands for the whole paper part and for this phase's writing).

New read-only inputs, `IN2` = `SP/gka_inputs_p2`: this brief; `session_note_closed.md` (my note, as frozen before
your pass; sha256 `353c9454f8acd8ad22d48fb3f89dcc711ab9bbef2f98b5f51cd0d5a2e926f72b`); `session_sample/` (my own
sample of the guard: harness, consoles, result files); `audits_phase1.txt`, `audits_phase1b.txt`,
`audits_phase2.txt`, `audits_phaseP1.txt` (my script audits of your record); `cite_check_blind_pass.txt`. A copy of
my failures file and of my clock file is added to `IN2` when I answer your hand-back; for this phase my failures
are quoted below. You write only under `A/paper/`, `A/text/` (new) and the log files of `A`.

## 1. What my review of Phase P1 found
1. My script audit of your record (copy made at 02:12 UTC; window from my send stamp 01:09:42 UTC): 52 tool calls
   (32 Bash, 17 Read, 2 Write, the hand-back); every message with exactly one tool call; one error-flagged result
   (02:07:53, your F5); no command without the leading `cd`, none with a second `cd`; no `lean` or `lake` command
   word; no network command; no git mutation; no `rm`; no `python3` without `-I`. My relative-path pattern matched
   four commands; I read all 32 submitted commands: none uses a relative repository path (the matches are your
   list-file patterns of the form `grep -x 'TurmiteLean/Parity/X.lean' <list>`). So "none" holds for the whole
   window, before the compaction too. Reads: the three permitted files of `docs/` inside the permitted ranges; a
   line count of the two unopened earlier files; no closed module; no evidence folder; nothing of my folders.
   Your scripts (`python3 -I`) renumbered and reworded your own two files and checked their tags; I note it in the
   provenance (text processing of your own files). The compaction (C1) and the two harness displays (HD1, HD2) are
   noted as you logged them.
2. State checks at 02:13:48 and 02:20:25 UTC: 19 entries (the author's 17, the record, the one modified script),
   nothing staged; the three baseline lists unchanged except the one script, the untracked digest unchanged.
3. Your pass: sha256 `d49a3350…6734`, claims `9c4001a0…c056`. My own citation check of it
   (`IN2/cite_check_blind_pass.txt`): 210 tagged quotations, 0 failures, 31 sources (30 repository files and the
   commission).
4. I found no error in the pass. It and my note agree, independently, on: the verdict (no terminal pair excluded;
   inconclusive; the first unsupported implication at the named half-edge ⟨x, b⟩); T_v = T_u and what the stopped
   shadow carries (your NP1, NP2); K, δ = 1 on K, K as a T_v curve, K versus M versus supp δ (NP5 to NP7); the
   witness location (NP8, NP10, NP11); the B1 to B3 and C exclusions at both returns (NP12); the decision cells on
   K for ρ ≥ 4 and the both-arcs case (NP14 to NP17); the exact E premises; node-7 E off K for every ρ (NP20 = my
   P7); F2's first conjunct without the mask hypothesis (NP21 = my G1); node-11 E off K for ρ ≥ 4 (NP22 = my P11);
   at ρ = 3 a node-11 role side on K in at most one history, with value 1, and the contact cell's own fossil
   half-edge there (NP25 at ρ = 3, NP26 to NP28 = my P11 at ρ = 3, G3).
5. What your pass has and my note has not: the u ↔ v symmetry with FirstSinglePass v u ρ (NP4); terminality as
   exactly the record inequality at + 2 (NP3); s and the role arc as one arc (NP9); anchor D and the mirror line
   (NP13, NP29); label persistence for every m ≤ ρ + 1 (NP19); the sites of the two contact laps (NP23); the
   companion anchor at every offset m ≤ ρ + 1 and the contact cells' one-sided anchors for every ρ (NP24, NP25);
   the domain transfer (NP30); NP31 with D included; the candidate lemmas CL1 to CL6. For NP13, NP23 and NP30 I read
   the statements you rely on at the displayed lines (`blank_axis_zero`, AxisZero.lean:124–126; `MeetsLine`,
   AxisIncidence.lean:48–49; `exchanged_single_iff`, Lap.lean:167–168; `AttachedAt` and `OnCompanion`,
   Companions.lean:30–35; `PiDomain`, `K2`, `Node7Domain`, `Node11Domain`, DecisionDomains.lean:64–68 and 189–193)
   and found them as you quote them.
6. ERRORS OF MINE in my note, found by me (my failures file, items 3 and 4, quoted):
   - item 3: "section 6, fourth bullet, says that a decision cell with one arc on K has its role arc on the other
     arc and is therefore a mask cell. For a node-11 cell at rho = 3 this is not established: lap u + 3 is the
     contact lap, the fossil arc may be the arc on K, or the other arc may lie on another curve of the support."
     Your Q2.7 (three cases) is the correct statement.
   - item 4: "section 7, last bullet, says that a freely labelled configuration 'satisfies every constraint
     examined here'. I exhibited no configuration and checked no list of constraints against one." Withdrawn; it
     does not enter the report. Your §5 ("No freely labelled configuration is presented") stands for both parties.
7. Your §7 item 7 (the names `Parity.blank` and `blank`) can be closed by source reading, without a Lean run —
   check it: `blank` is defined once, `def blank : SymbolField := fun _ => 0` (Returns.lean:44, namespace
   `TurmiteLean.Parity`), with `theorem blank_blockAligned : BlockAligned blank` (Returns.lean:46); `historyParity`
   takes `(σ₀ : SymbolField) (hb : BlockAligned σ₀)` (DecisionDomains.lean:269); Shadow.lean opens
   `TurmiteLean.Parity` (its line 47; look at the namespace and open lines of the other Highways modules you
   cite); so the kernel-checked statement `historyParity Parity.blank
   blank_blockAligned u ⟨x, s⟩` (MaskArcs.lean:140) is well typed only if `blank_blockAligned : BlockAligned
   Parity.blank`. Say what this reading establishes and what it does not.
8. What my note has and your pass has not — TO BE CHECKED BY YOU before any of it enters the report:
   - (S1) Persistence of K ITSELF, from the collision hypotheses (not from base-tiling equality). Claim: under (H)
     every cell c with a side on K has `visitCount (lapIter (u + m) Parity.blank) c = 0` for every m < ρ. My chain:
     a count ≥ 1 puts a side of c on Γ_{u+m} (`untouched_iff`, Transport.lean:24), where δ = 0
     (labelDifference_zero_on_gamma, m ≤ ρ); c also has a side with δ = 1; so its two arcs carry different δ and
     c ∈ M (the converse you mark NP in §2.7); `zero_below` (m < ρ) contradicts the count. Hence
     `UntouchedDuring (lapIter u Parity.blank) ρ c` (Transport.lean:109; with the composition of `lapIter` that
     F2's own proof uses for its `hunt`) and `iter_tile` (Transport.lean:140): the
     tiles of T_{u+m} and T_u agree at every cell of K for m ≤ ρ. With CURVE LOCALITY (a curve of T is a curve of
     T′ when the tiles agree at its cells) K is the T_{u+m} curve through ⟨x, b⟩ for every m ≤ ρ. I did not find a
     declaration of curve locality in the files I searched (Transport, Lap, DecisionDomains, Companions,
     ComponentToggle by name pattern): search the permitted files for one; if there is none, the link is uncited
     and this half of (S1) is reported as mine, with that gap named. Compare with your NP5 ("K need not be a curve
     of T_{u+k}") and NP29 (the T_{u+m} curve through K): what changes if (S1) holds?
   - (S2) At ρ = 3, in the history w whose label on K is 1 (your NP25): with (S1) at m = 3, K is itself the
     lap-(w + 3) companion attached at the contact cell x; its cells on Γ_{w+3} are contact cells; each of its cells
     z off Γ_{w+3} lies in `Node11Domain Parity.blank w` (PiDomain at w + 2: on that companion, off Γ_{w+2} by the
     count 0, off Γ_{w+3} by the case; off K2_w by the counts 0 at w, w + 1 and by companion_zero) and its arc on K
     is a fossil arc; a node-11 E instance in a valid context there needs K to pass z on both arcs. Check each
     clause.
   - (S3) A uniform necessary condition IN ONE HISTORY. Call a T_w curve off Γ_w ANCHOR-FREE AT w when none of the
     library's base-return anchors has it as its curve: it passes no cell of Γ_w, of Γ_{w+1}, of Π_w and no
     unvisited cell (B1 to B3, C), it does not meet the mirror line (D), and no valid decision context at w has its
     start on it with the role side connected in T_w (E, either kind). Claim: under (H), K is anchor-free at u AND
     at v when ρ ≥ 4 (your NP31), and at ρ = 3 it is anchor-free at the return w ∈ {u, v} whose label on K is 0
     (node-7 role sides off K, NP20; no lap-(w + 3) companion half-edge on K in that history, NP24). So every
     terminal pair needs an odd blank return with an anchor-free curve, and ANCHOR COMPLETENESS at odd blank
     returns (every T_w curve off Γ_w carries one of B1, B2, B3, C, D, E at w) would exclude every terminal pair
     and, through `terminal_sliding`, every ordered odd collision. Anchors.lean:28 calls the anchors sufficiency
     results; completeness is not established anywhere I read. Check the claim, its quantifiers ("the selected K"
     or "every curve of supp δ"?), and whether it is circular; say whether it is a "strictly weaker necessary
     condition" in the commission's sense and which terminal pairs a proof of completeness would exclude.
   - (S4) My remark on recognition at the selected x (note, section 6, last bullet): with start ⟨x, b⟩, an entry
     half-edge at x other than the normalised start is the entry of the role arc (`entry_other_arc`,
     DecisionAnchor.lean:255), which is off K, so `hconn` of `E_recognised` fails at x. Check it against lines 255
     to 300.
   - (S5) My candidate G2 (note, section 8) against your CL2: which formulation is the smaller one?

## Step 1 — your adversarial reading of my note → `A/paper/review_of_session_note.txt`
Read `IN2/session_note_closed.md` in full, against the sources and against your pass. Check every step and every
"KT" it names (does the declaration exist at that line, with that statement, under those hypotheses? my line
numbers were corrected by script once, see my failures item 1 below). Findings N-1, … each MATERIAL (the step is
wrong or unsupported: it does not enter the report) or WORDING, counts at the end. My own items 3 and 4 above are
listed as "found by the session". For (S1) to (S5) and point 7 say CONFIRMED (with the declarations you used),
CONFIRMED WITH A CHANGE (state it) or NOT CONFIRMED. A step of mine that you cannot confirm is reported as mine and
unconfirmed, or left out — never silently repaired. Then a table of ALL deductions that will enter the report, each
marked: "both" (in your blind pass and in my note, independently), "subagent" (your pass), "subagent; statement of
the cited declarations read by the session" (point 5), or "session, checked by the subagent in Phase P2".

My failures so far (quote them in Part C as stated by the session): item 0, a zsh "bad substitution" in the command
that was to fill your input folder, 2026-12-01 about 23:29 GMT, repaired by rewriting all inputs from the base
commit's blobs; item 1, in the first writing of my closed note I typed a time and the cited line numbers from
memory, fourteen line numbers wrong, corrected by script before anyone read it; item 2, the first run of my own
sample of candidate v1 was void through my harness's PATH order (Apple's python3 3.9.6 found first); items 3 and 4
as quoted in point 6. The complete file is added to `IN2` with my answer.

## Step 2 — the report, in scratch: `A/text/main_text_v1.md`
(The repository file will be `docs/m2_focused_archive_guard_component_k_anchor_e_report.md`; in `A` no file name
contains the letters of rule 13.) One document, at most 6,700 words in all by your counting script (code spans and
citations count):

Title; a line naming the branch and the baseline commit; then
- **Summary** (at most 200 words): the guard first (what was repaired, the controls, one production run, five
  outputs identical), then the paper verdict (no terminal pair excluded; what is new; the first unsupported
  implication, at the named half-edge).
- **Part A — the focused driver's archive guard** (at most 1,900 words). A1 the finding, REPRODUCED on the base
  script in a replica (which control; what the base did). A2 the guard as repaired: where it sits, the checks in
  their order, the classes, the refusal form (status 2, the diagnostic, nothing created, no Lean or Lake); what is
  retained (existing-directory parent, exclusive leaf creation, a hyphen leaf as an ordinary pathname); the
  reference (`scripts/verify_parity.sh`, unchanged) and every departure from it; the archive identities on the
  whole chain (G3b) and why (my own sample found the gap in MY specification: the two planted probes). A3 the
  commission's cases against the controls, as a table (group; cases; base → repaired; ACTUAL or SIMULATED; which
  volume mode), with the counts of the runs of record (r7) per mode. A4 the session's independent sample: 39 cases
  on candidate v1 (37 met on the scratch volume, 35 on the case-sensitive image; the unmet ones are the two planted
  probes on both and, on the image, the two cases whose own note says the case-sensitive outcome is the opposite
  one), 54 cases on candidate v2 (54 met on the scratch volume, 52 on the image, the two others being those same
  two cases) — take every number from `IN2/session_sample/`. A5 the ONE production run: the destination, start,
  end, exit status, last line, which `python3` and `lake`; the five files with size, sha256 and the result of each
  comparison (yours against the base commit's blobs; mine, by `cmp`, against the base blobs AND against the files
  of the earlier archive's `focused/` in the working tree); the three signatures and the 18 audited declarations;
  what differs in the captured output and why. A6 limits and open points, each named exactly (L1 to L10 as they
  stand for the placed script; an archive name leading high up refuses everything beneath it; a refusal names an
  entry of `docs/`). Say who decided what: the specification G0 to G9 and G3b, the acceptance of your design
  answers, and the session's sample are the session's; the implementation, the control harness and every run are
  yours.
- **Part B — the paper audit** (at most 3,800 words; the full blind pass is evidence, so be concise and exact).
  Built from YOUR pass; add from my note only what Step 1 confirmed. B0 status words and (H); B1 the equal base
  data unfolded; B2 the witness, s at its stated offset, b, K, the disputed equality at the named half-edge BEFORE
  h_u(K) or h_v(K) is used, K versus M versus supp δ; B3 locating the witness (ρ = 3, ρ = 4, ρ ≥ 5 apart); B4 the
  anchors (the known exclusions, D, the observation at u + 2, the fields available and denied, x, an arbitrary
  decision cell z, both arcs on K, what the base data force); B5 the exact E premises for each node kind and each
  history, the decision bit, recognition; B6 which premises transfer (the endpoint, the strict conditions, the
  mask hypothesis, the contact lap at ρ = 3, some side / a common side / recognition in both, distinct sides or
  sites, base-tiling equality versus persistence — with (S1) if confirmed, as persistence DERIVED from the
  collision hypotheses); B7 the verdict by case with the quantifier of every exclusion and "precisely which
  terminal pairs a successful argument excludes" (with (S3) if confirmed); B8 circularity; B9 new deductions and
  candidate lemmas, each with its status and WHOSE it is; B10 what is not established. Statuses KT / EP / NP / OPEN
  at every step. A paper deduction is never called proved; "kernel-checked" only for inherited theorems.
- **Part C — provenance** (at most 800 words): what was actually run in this milestone and by whom (the control
  suites in replicas and on disposable images; the session's sample; the ONE production run of the focused driver)
  against earlier evidence not rerun (the nanoda and full-verifier records are prior evidence, kept; the
  commission: "The five-file focused comparison suffices for this guard-only change."); credits by party;
  failures, reruns, breaches and harness displays BY PARTY — yours from your logs, mine quoted from this brief —
  each with its time; what is NOT claimed (no theorem was added or changed; Part B is not kernel-checked; whether a
  collision exists stays open).

Rules for the text: citations as in your pass (`[M2:path:line]`, `[C:line]`), every tagged quotation verified by
your checker; every number from an output or a file you name; no blanket conduct sentence (say what each party did
and did not do); no untracked file name of the author anywhere; no file of `A` cited by a name that will not exist
in the evidence folder — where the text points to evidence use the path it WILL have under
`docs/m2_focused_archive_guard_component_k_anchor_e_evidence/`: `guard/guard_change.diff`;
`guard/spec_check_v2.txt`; `guard/candidates/` (both candidates, `diff_v1_v2.txt`, the static checks);
`guard/controls/` (the harness of record `gka_guard_controls_v2.py`, `results_cs_r7.tsv`, `results_ci_r7.tsv`,
`console_cs_r7.txt`, `console_ci_r7.txt`, `k17_table_r7.txt`, `cross_mode_r7.txt`, `compare_v1_r4_v2_r7.txt`, a
README on how to rerun; `guard/controls/earlier_runs/` for the other runs); `guard/session_sample/` (my harness,
consoles, result files); `focused/` (exactly the five files of the production run); `focused_run/`
(`focused_run_output.txt`, `start.txt`, `end.txt`, `output_vs_record.diff`); `paper/` (`blind_pass.md`,
`blind_claims.txt`, `session_note_closed.md`, `review_of_session_note.txt`, the citation checks); `process/`
(briefs, logs of both parties, audits, failures by party). Do not create those files: the placement is a later
phase.

Keep, beside the text: its word-count output and `A/text/cite_check_main_v1_out.txt`. `A/text/main_text_v1.md` is
frozen when you hand back (later changes go into `_v2`).

## STOP conditions
Rule 12 (a harness refusal). A step of Step 1 would need a Lean run to be believed: do not run it; mark it and say
what would settle it. A source you need lies outside the permitted files: say which, do not open it.

## Hand-back P2 (final message; concise)
First line `PHASE P2 COMPLETE: reading of the note done; first version of the report in scratch; nothing placed` or
`STOPPED: ...`. Then: the reading (counts; each finding in one line; (S1) to (S5) and point 7 with their verdicts
and the declarations used); the text (path, sha256, lines, words in all and per part, citation check); what of my
note you did NOT take over and why; every failure, rerun, breach and harness display with its clock reading — count
your messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; whether your context was compacted; what you did NOT do.
