# Commission — bounded Lean milestone: strict duration bounds for confined actual-walk intervals, with a corner-excluded carrier for compatible blank returns (recorded verbatim)

Received 2026-11-12, as the orchestrating session dates it (its clock: the author pasted the commission after the orchestrating session's relay of the previous milestone — its last clock entry before that relay reads 06:30:57 GMT — and before its first clock reading for this milestone; no arrival timestamp exists; that first reading, 20:32:52 GMT, came with its preflight, which read HEAD `25ce4bea5d46a158ced19175a0dba19eb558c99c` on `lean/m6-corner-avoidance-2026-11-11`, repository root `/Users/liamwelsh/Claude/turmite-lean`, 17 porcelain lines in normal mode, all `??` (`backups/` and sixteen `docs/postrelease_*` entries), and no modified or staged tracked file; it wrote the commission file at 20:33:16 GMT (the file's modification time); it touched its protected-tree marker at 20:33:33 GMT; by 20:33:37 GMT it had hashed the baseline — the 60 evidence archives (the verifier's 59 `historical` entries plus `docs/m6_corner_avoidance_evidence`), 555 files, and the 4,782 tracked files — and it counted 1,514 entries with `--untracked-files=all`, 66 local branches before the new one, four tags and no upstream; it did not run `lean --version`; while preparing the milestone's brief it ran scratch probes from inside the repository through `lake env lean`, nothing written into the repository: (i) 20:41:14–20:41:17 GMT, statements only, exit 0, no diagnostic — four scratch definitions in a scratch namespace (the definitions [D1]–[D4] of the brief's §9, needed to write the later statements), 29 draft statements elaborated as propositions (`#check (… : Prop)`) and 56 `#check @` of reviewed and core names, no `theorem`, no `example`, no proof; (ii) a finite-table probe, one attempt, 20:41:43–20:41:44 GMT — three scratch `example`s closed by case analysis and `decide` (the finite tables that the brief fixes as [S1], [S2] and [S3], with a scratch copy of [D2]) and one arithmetic identity, `∀ m, 2 ^ (2 * m) = 4 ^ m`, closed by `rw [Nat.pow_mul]`; only the deliberately failing sanity example reported its error; finite facts about `Side` and `Bool` and an identity of natural numbers only; (iii) 20:51:47–20:51:51 GMT, statements only, exit 0, 29 propositions elaborated, no diagnostic — a scratch file built by script from the blocks of the brief's §9, with the four definition texts [D1]–[D4] as scratch definitions in a scratch namespace, no `theorem`, no `example`, no proof; no walk-level statement of this milestone ([S4]–[S29]) was proved by the orchestrating session, while the three finite tables [S1], [S2], [S3] and the power identity were checked by it in scratch `example`s; it finished the brief at 20:52:19 GMT); recorded 2026-11-12 20:55:36 GMT, before any other work of the milestone, with branch `lean/m6-confined-duration-2026-11-12` checked out at commit 25ce4bea5d46a158ced19175a0dba19eb558c99c. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-confined-duration-2026-11-12`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-12 20:53:19 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`; the pin in `lean-toolchain`, read at 20:54:24 GMT, is `leanprover/lean4:v4.34.1`); before that preflight it had confirmed, at 20:52:54 GMT, the sha256 of its brief (2bb6951ba9e4192f4aabb53cc62561bd22780c76c5d11bb13f662134b2f96926), its 387 lines and 97,265 bytes, and it then read the brief in full with the file-reading tool, in calls that printed no clock time; at 20:53:30 GMT it checked that none of `docs/m6_confined_duration_instruction_verbatim.md`, `docs/m6_confined_duration_report.md`, `docs/m6_confined_duration_evidence` and the four planned modules (`TurmiteLean/Parity/CarrierCode.lean`, `TurmiteLean/Parity/ConfinedDuration.lean`, `TurmiteLean/Parity/EqualVisitedDuration.lean`, `TurmiteLean/Parity/CornerExcludedDuration.lean`) existed, and confirmed the commission file's 122 lines, 6,727 bytes and sha256, the corner-avoidance report's 34,317 bytes, 378 lines and sha256 (ff978adada3897ed1801969f924548f6c2d868015578e69ea1c197b0d9e0b8a0) and the size (4,587,604 bytes) and sha256 (e9c592657aa3332fde6c509dc5acdeb7af836785d02e0bb4e5584ab13f1f6d0a) of the orchestrating session's byte copy of the previous milestone's agent transcript; at 20:53:37 GMT it read the baseline counts in `docs/m6_corner_avoidance_evidence/verify_parity_output.txt` (line 203 "Prepared signatures for 6107 named parity-certificate declarations.", line 205 "Kernel dependency audit passed for 10740 parity-certificate declarations.") and counted the 10,740 lines of `docs/m6_corner_avoidance_evidence/kernel_axiom_audit.txt`; at 20:53:46 GMT, with `git ls-files` and `shasum -a 256 -c` run from inside the repository against the orchestrating session's lists, it found the 60 archives' 555 tracked files present and unchanged (555 OK), and counted 4,782 tracked files and 1,514 entries with `--untracked-files=all`; at 20:54:01 GMT it printed the commission in full and read it; at 20:54:08 GMT it read the format of `docs/m6_corner_avoidance_instruction_verbatim.md` and `AGENTS.md`; at 20:54:24 GMT it counted 67 local branches and four tags, read the branch's reflog entry (`branch: Created from HEAD`, 2026-11-12T20:33:47Z), and confirmed that `lean/m6-corner-avoidance-2026-11-11` resolves to the same commit, that `git diff --stat HEAD` and the index are empty and that the branch has no upstream; at 20:54:57 GMT, with `shasum -a 256 -c` against the orchestrating session's list, it found the 4,782 tracked files unchanged (4,782 OK). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-confined-duration-2026-11-12` from that commit (the HEAD of `lean/m6-corner-avoidance-2026-11-11`) at 2026-11-12 20:33:47 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-confined-duration-2026-11-12`, alone in its own command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (67 local branches after it); its reflog entry (20:33:47Z) precedes the milestone's agent's preflight (20:53:19 GMT). This record makes no self-assessment of the milestone's agent's commands (towards the protected trees `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` included): the orchestrating session audits them from the transcript. The record was written in the milestone's scratch directory at 20:55:36 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (122 lines, 6,727 bytes, sha256 c661a6d5a26008968f6936c5fe3c3c4d19a8ca0ae628fb7bbe017cb8f6a3138b), not retyped.

---

Begin a bounded Lean milestone: strict duration bounds for confined actual-walk intervals, with a corner-excluded carrier for compatible blank returns.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
25ce4bea5d46a158ced19175a0dba19eb558c99c.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock before substantive work. Target Git operations explicitly at the repository.

Preserve frozen M6 files, all existing definitions and theorem statements, and every evidence archive. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched. Use the pinned toolchain.

No concrete trajectory or candidate evaluation, synthetic example, Golly run, extraction, empirical validation, push, tag, amendment or Addendum 4 work is authorised.

The statements below are proof targets. Report an obstruction rather than silently weakening them.

1. Append the review correction.

Append a concise labelled correction to
docs/m6_corner_avoidance_report.md, preserving every existing byte.

Record the hand-back’s disclosures:
- the failed patch-script attempt at 23:09:44;
- citation-check failures at 23:10:22 and 23:10:42, with a checker edit between them;
- the failed output redirection at 22:49:42 prevented the verifier from starting; “typing error” describes the agent’s explanation, not something established by the transcript;
- origin_not_corner_of_common_visited was an additional corollary beyond the original commission.

Verify these details against the transcript if available; otherwise attribute them explicitly to the orchestrator’s review. Retain the valid extra corollary. Do not alter archived evidence.

2. Prove the finite-carrier duration theorem.

For an arbitrary start field σ₀, natural times a ≤ b, and a duplicate-free finite list L of cells, assume only confinement of the actual head:

  ∀ n, a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L.

Writing m = L.length, prove:

  b - a + 1 ≤ 2 * m * 4^m,

and hence:

  b - a < 2 * m * 4^m.

This counts the states at BOTH endpoints. Do not require a closed pose, endpoint rotor equality, block alignment, finite initial support, visited-set equality or oddness.

Derive m > 0 from confinement. Handle a = b and the impossible empty carrier explicitly.

3. Establish the counting argument from the reviewed walk.

Derive that symbols outside L remain equal to their values at time a throughout [a,b], using actual absence of departures.

Give a finite encoding, or an equivalent explicit counting proof, for:
- the head’s position in L;
- its two possible Arrival-compatible headings at that cell;
- the four-valued symbols on L.

Prove the bound 2 * m * 4^m. Derive Arrival from the actual walk. Do not use four unrestricted headings and silently change the advertised bound.

Show that equal codes at two times in this interval imply equal head cells, headings and FULL symbol fields: equality outside L must come from the derived stability.

Apply core_state_no_repeat and a proved finite pigeonhole argument. Reuse reviewed finite-coding and pigeonhole lemmas where appropriate, but do not substitute the older projection bound, which counts visitedness and crossing counters.

No finite-state cardinality, code injectivity or outside-field equality may be assumed.

4. Apply it to equal-visited-set blank returns.

Write T_k for the existing blank returnTime and V_k for
visitedIter k blank emptyVisited.

For i < j with V_i = V_j, and any duplicate-free list L presenting that common set exactly, derive confinement throughout the CLOSED interval [T_i,T_j] and prove:

  T_j - T_i < 2 * L.length * 4^L.length.

Derive finite presentation existence from the reviewed visited-finiteness results.

This theorem needs no rotor equality, oddness or stored-record equality. Handle the zero-return issue through the existing visitedness facts rather than an additional hypothesis.

This bounds the actual duration T_j - T_i. Distinguish it from the older bounded-representative theorem. It does not bound T_i, T_j or the absolute return indices from these hypotheses.

5. Sharpen the carrier using the reviewed corner avoidance.

Now also assume equality of the full rotor fields at i and j.

Define semantically the remaining carrier A by:

  A c ↔ V_i c = true ∧ ¬ IsCornerCell V_i c.

Prove that every head position throughout [T_i,T_j] belongs to A.

For n < T_j, use the reviewed corner_avoidance theorem. Handle n = T_j separately through the common return pose and the already-covered time T_i. The closing arrival is included in this state-counting theorem even though it remains excluded from departure counts.

Derive a duplicate-free finite presentation K of A and prove:

  T_j - T_i < 2 * K.length * 4^K.length.

Prove K is nonempty under the collision hypotheses. Give the corresponding corollary for i < j and BlankReturnDataEq i j.

A is a finite confinement carrier, not an asserted authentic visited set. Delete corners only once. Do not apply blank-return corner-symbol theorems to A or iterate corner deletion.

These are semantic existence and duration theorems, not an executable carrier generator, index-recovery procedure or modification of the oracle interface.

6. Verify and report.

Use additive modules and necessary integration edits, plus the authorised report append.

Reconfirm the baseline:
- 6,107 named signatures;
- 10,740 kernel records;
- 60 existing evidence archives, 555 files, including
  docs/m6_corner_avoidance_evidence.

Protect these archives before any verifier write. Run the established fresh-destination verifier, scratch refusal rehearsal, signature and kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Record failed attempts accurately.

Audit especially:
- arbitrary start fields in the general theorem;
- deriving outside-carrier stability;
- two headings from Arrival;
- inclusion of both endpoint states and the strict bound;
- deriving confinement in both return applications;
- the distinction between an authentic visited set and the reduced carrier;
- absence of unnecessary oddness, record or rotor hypotheses.

Write a concise correspondence report distinguishing proved results from open questions. Commit only authorised paths, locally, without pushing or amending.

Stop before proving or refuting OddBlankReturnDataInjective, constructing a collision, iterating corner deletion, changing C2 or replay budgets, implementing an anchor, resolving U1, integrating recovery into M6/M7, eliminating residual inputs, empirical execution or Addendum 4.
