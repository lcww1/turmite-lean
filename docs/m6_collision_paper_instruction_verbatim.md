# Commission — paper-only milestone: absolute return bounds and a focused attack on permitted-data collisions on R (recorded verbatim)

Received 2026-11-13, as the orchestrating session dates it (its clock, GMT: the author pasted the commission after the orchestrating session's relay of the previous milestone — its last clock entry before that relay reads 07:42:53 — and before its first clock reading for this milestone; no arrival timestamp exists; that first reading, 08:44:05, came with its preflight, which read HEAD `0f4f11ac36868b430ac7126392c195f335835ca8` on `lean/m6-confined-duration-2026-11-12`, repository root `/Users/liamwelsh/Claude/turmite-lean`, 17 porcelain lines in normal mode, all `??` (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`), no modified or staged tracked file, 67 local branches, four tags, 4,816 tracked files and no upstream; it wrote the commission file at 08:44:28 (the file's modification time); it touched its protected-tree marker at 08:44:41; by 08:45:15 it had hashed the baseline — the 61 evidence archives (the verifier's 60 `historical` entries plus `docs/m6_confined_duration_evidence`), 583 files, and the 4,816 tracked files; at 08:45:33 it created the branch `lean/m6-collision-paper-2026-11-13` from that commit with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-collision-paper-2026-11-13`, alone in its command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (68 local branches after it); while preparing the milestone's brief it read the repository's sources and reports, read Codex's scratch file named in the commission (09:20–09:30; sha256 `4fc1997c877a8da2bc1a4dd11eb677046865979be16fccb5c6e328cf524ebd0f`, 1,195 bytes, modification time 08:29:07; the sha256 of its log given as `b5bc58c5…dded`, two axiom lines, both `[propext, Classical.choice, Quot.sound]`) and ran its own scratch probe outside the repository through `lake env lean` from inside the repository: run 1, 09:33:40–09:33:44, exit 1 (two tactic errors of its own: a `decide` with a free variable; a `decide` over a `Rotor`-quantified table), patched; run 2, 09:37:37–09:37:38, the complete probe, exit 0, no diagnostic, eleven axiom lines within {`propext`, `Classical.choice`, `Quot.sound`}; a conformance run of seventeen fixed statement texts against the probe, 09:42:52–09:42:56, exit 0; that probe was written after the orchestrating session had read Codex's file, so its check of the absolute bound is not blind); recorded 2026-11-13 10:06:32 GMT, before any other work of the milestone, with branch `lean/m6-collision-paper-2026-11-13` checked out at commit 0f4f11ac36868b430ac7126392c195f335835ca8. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-collision-paper-2026-11-13`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-13 10:04:22 GMT (the unfiltered working tree, `git status --porcelain=v1`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`; 4,816 tracked files; no staged or modified tracked file; no upstream; four tags; 68 local branches); before that it had confirmed, at 10:03:29 GMT, the sha256 of its brief (415b0d884ebd51ba57438e6e3d82e2fa58199e53876cebdcd2a4d8573fefee9f), its 92 lines and 32,313 bytes, printed the brief from inside the repository (the tool displayed only a preview of that output) and read it in full with the file-reading tool, printed the commission in full and read it (clock line 10:04:06 GMT), and read `AGENTS.md`; at 10:04:30 GMT `lake env lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`, the compiled `.lake/build/lib/lean/TurmiteLean/Parity/All.olean` was present, none of `docs/m6_collision_paper_instruction_verbatim.md`, `docs/m6_collision_paper_report.md` and `docs/m6_collision_paper_evidence` existed, and it confirmed the commission file's 117 lines, 6,980 bytes and sha256 and the confined-duration report's 33,494 bytes, 393 lines and sha256 (ada4ce5ce0846db5deca6d4516230269538cedd5be49cff876f2d0c3ad90d843); at 10:04:41–10:04:44 GMT, with `shasum -a 256 -c` run from inside the repository against the orchestrating session's lists (sha256 064d64b54c407513e32ade20eddb749fbf34d16f66e5b33f3f99109381867f1e, 583 lines; sha256 aa23cda5bfe24c3a71cf240715bb6198443d681793f9f1a35598d54c22424f39, 4,816 lines), it found the 61 archives' 583 files and the 4,816 tracked files present and unchanged (583 OK and 4,816 OK, both checks exit 0; a first count of the second output with the unanchored pattern `FAILED` matched five `OK` lines whose path contains the directory name `archive_phase2_readonly_FAILED`, and the anchored recount found no failed line). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent, which runs no branch command. This record makes no self-assessment of the milestone's agent's commands (towards the protected trees `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` included): the orchestrating session audits them from the transcript. The record was written in the milestone's scratch directory at 10:06:32 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (117 lines, 6,980 bytes, sha256 ca0827c03487710cbc05538bdfd149f3fde0b768cac848a37ff3d3b2d3089ff1), not retyped.

---

Begin a paper-only milestone: absolute return bounds and a focused attack on permitted-data collisions on R.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
0f4f11ac36868b430ac7126392c195f335835ca8.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock before substantive work. Target Git operations explicitly at the repository.

Preserve frozen M6 files, all Lean sources, definitions and theorem statements, verification scripts and evidence archives. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched.

This milestone authorises mathematical investigation and a paper report. It authorises no concrete trajectory or candidate evaluation, synthetic example, empirical run, Golly run, extraction, push, tag, amendment or Addendum 4 work.

Scratch Lean checks are permitted solely to check symbolic statements or deductions from existing theorems. Keep them outside the repository. Do not run the full verifier or regenerate evidence.

1. Append the scope correction.

Append a concise labelled correction to
docs/m6_confined_duration_report.md, preserving its existing bytes.

The general confined-interval theorem, combined with
blank_head_visited_upto_return, gives an absolute bound for every positive blank return j:

If L is duplicate-free and presents V_j exactly, then

  T_j < 2 * L.length * 4 ^ L.length.

The proof applies confined_interval_duration_lt with a = 0 and b = T_j. Confinement follows from blank_head_visited_upto_return.

Then returnTime_ge gives

  j < 2 * L.length * 4 ^ L.length.

Independently check this deduction. Codex’s accepted scratch proof is at
/private/tmp/m6-duration-review-iyu_s9qu/ReviewAbsoluteBound.lean;
derive it directly from the repository if that temporary file is unavailable.

State precisely:
- this bounds the actual positive return, not merely a representative;
- it requires no collision, rotor equality, stored-record equality or oddness;
- the zero return requires separate treatment;
- the full visited set supplies the prefix carrier;
- the corner-excluded carrier is established only for the intervening collision interval;
- the original “no absolute-time or index bound” wording came from Codex’s commission.

The failed bare-name conformance check for replacing the interval bound by an absolute bound only demonstrated a statement mismatch. It did not establish that the absolute bound was false or unavailable.

Also record, briefly and with attribution or transcript verification, the two disclosed wrong-path file reads at 21:01:26–27. Do not rewrite the existing chronology or alter archived evidence.

2. State the remaining problem exactly.

Use the unchanged definitions BlankReturnDataEq and OddBlankReturnDataInjective.

A hypothetical counter-instance consists of independent odd indices i < j with:
- equal visited sets;
- equal full rotor fields;
- equal complete stored records, including dependent N and π with their original timestamps.

The reviewed equivalence identifies exclusion of all such pairs with DeterminedByData. Do not replace full record equality by its erasure or by selected fields.

Explain what the absolute bound adds: for one fixed finite visited set, all compatible positive return indices and times are bounded. Explain why this does not settle the universal claim over arbitrarily large visited sets.

Do not build another search procedure or change C2 budgets in this milestone.

3. Make the full stored-record equality do mathematical work.

Assume a hypothetical counter-instance and audit the precise additional constraints supplied by each relevant record field.

Use the reviewed actual-return classification to define the difference of the actual crossing labels. Keep distinct:
- that label difference on half-edges;
- the cells where endpoint symbols differ;
- the entire footprint of the intervening walk.

Identify which vanishing and agreement statements are already kernel-checked, which follow on paper, and which remain conjectural. Keep all lap indices and timestamps explicit.

An admissible reflection-invariant certified alternative is not, by itself, another actual blank return. Do not replace the reachability problem by certificate consistency.

4. Investigate one concrete collision-exclusion route.

The primary route is to combine the full-record restrictions with the extremal/corner structure of the intervening actual walk.

Examine a prescribed corner of that interval’s own footprint:
- what follows about its departure count and initial symbol under endpoint rotor equality;
- whether it must lie outside the regions protected by record equality;
- whether those facts yield a contradiction or merely constrain where the interval can occur.

Do not substitute the existential witness of extremal_single_visit for an arbitrary prescribed corner. Any stronger prescribed-corner conclusion needs its own argument.

If pursuing propagation to later returns, derive every propagated equality. In particular, do not assume equal residual parity answers or invoke conditional transducer correctness as though it supplied them. Identify exactly where such an argument would become circular.

Do not iterate corner deletion without a new theorem establishing the hypotheses needed for each step.

5. Deliver a mathematical verdict.

Aim for one of:
A. A complete paper proof excluding all permitted-data collisions, with every new lemma and dependency explicit.
B. A substantive new necessary condition or invariant, together with the exact remaining gap.
C. A precise obstruction to the proposed route, identifying the first unsupported implication.

A restatement of injectivity or determination under another name is not a new invariant. Distinguish a genuinely stronger usable lemma from an equivalent formulation of the goal.

If the route remains open, recommend one sharply stated next theorem, explain why it advances the problem, and give its exact assumptions and conclusion. Do not automatically commission its implementation.

Do not claim determination, residual elimination or executable recovery unless the relevant argument has actually been supplied.

6. Preserve and report.

Only add the verbatim record and the new paper report, and append the authorised correction to the confined-duration report.

Reconfirm and preserve:
- 6,140 signatures and 10,799 kernel records;
- all 61 existing evidence archives, 583 files;
- every existing Lean source and script.

Use exact source citations for load-bearing facts. Keep the report focused on the mathematical argument; place routine audit details separately.

Record scratch-check attempts honestly. Commit only authorised paths, locally, without pushing or amending.

Stop after the paper verdict. No new formalisation layer, operational integration, empirical execution or Addendum 4.
