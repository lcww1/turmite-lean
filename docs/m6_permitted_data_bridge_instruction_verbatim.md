# Commission — bounded Lean milestone: the permitted-data bridge and the exact reduction of determination on R to return-data injectivity (recorded verbatim)

Received 2026-11-11, as the orchestrating session dates it (its clock: the author pasted the commission after the orchestrating session's relay of the previous milestone — its last clock entry before that relay reads 00:37:30 GMT — and before its preflight; no arrival timestamp exists; the orchestrating session's preflight at 18:25:56 GMT read HEAD `f0324f70adc8c40aeaea37fc78bef7faf9d6d229` on `lean/m6-return-separation-2026-11-10`, repository root `/Users/liamwelsh/Claude/turmite-lean`, 17 porcelain lines in normal mode, all `??` (`backups/` and sixteen `docs/postrelease_*` entries), and no modified or staged tracked file; it wrote the commission file at 18:26:18 GMT (the file's modification time); it counted 4,717 tracked files, 1,514 entries with `--untracked-files=all`, 64 local branches before the new one, four tags and no upstream; by 18:26:48 GMT it had hashed the baseline — the 58 evidence archives (the verifier's 57 `historical` entries plus `docs/m6_return_separation_evidence`), 501 files, and the 4,717 tracked files — and touched its protected-tree marker; it did not run `lean --version`; while preparing the milestone's brief it ran two scratch probes from inside the repository through `lake env lean` (18:31:05–18:31:10 and 18:37:57–18:38:01 GMT, each exit 0, no diagnostic), both statements only: two scratch definitions in a scratch namespace (the relation and the injectivity property, needed to write the later statements) and the proposed statements elaborated as propositions (`#check (… : Prop)`) — the first on a draft of the statements together with `#check @` of the reviewed names the brief cites, the second on the seventeen statement blocks extracted by script from the brief; neither probe contains a `theorem`, an `example` or a proof, no commissioned theorem was proved by the orchestrating session, and nothing was written into the repository); recorded 2026-11-11 18:43:14 GMT, before any other work of the milestone, with branch `lean/m6-permitted-data-bridge-2026-11-11` checked out at commit f0324f70adc8c40aeaea37fc78bef7faf9d6d229. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-permitted-data-bridge-2026-11-11`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-11 18:40:11 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`; the pin in `lean-toolchain` is `leanprover/lean4:v4.34.1`); before that preflight, in commands that printed no clock time, it had confirmed the sha256 of its brief (b9309ecade2b7973b5603e5591496ec3f2b9961f53e763542102c878fc8594b8) and the commission file's 112 lines, 6,756 bytes and sha256, and read the brief and the commission in full; between 18:40:25 and 18:41:18 GMT, in commands that printed no clock time, it checked that none of `docs/m6_permitted_data_bridge_instruction_verbatim.md`, `docs/m6_permitted_data_bridge_report.md` and `docs/m6_permitted_data_bridge_evidence` existed, confirmed the return-separation report's 26,144 bytes, 334 lines and sha256 (43fd34ee67a7235b3b43ad49c41b54b88bbd51d7cdc094b09c65b00679f5b8ac) and the size (4,023,957 bytes) and sha256 (cac00863e6c80298c89fab104285c03bdb73aef413aa1d5923aebc49651b379d) of the orchestrating session's byte copy of the previous milestone's agent transcript, read the baseline counts in `docs/m6_return_separation_evidence/verify_parity_output.txt` (line 196 "Prepared signatures for 6059 named parity-certificate declarations.", line 198 "Kernel dependency audit passed for 10677 parity-certificate declarations.") and counted the 10,677 lines of `docs/m6_return_separation_evidence/kernel_axiom_audit.txt`, and, with `git ls-files` and `shasum -a 256 -c` run from inside the repository against the orchestrating session's lists, found the 58 archives' 501 tracked files present and unchanged (501 OK; its own hash list of them equal to the orchestrating session's); at 18:41:33 GMT it counted 65 local branches and four tags, read the branch's reflog entry (`branch: Created from HEAD`, 2026-11-11T18:27:01Z), and confirmed that the branch has no upstream, that `git diff --stat HEAD` and the index are empty, that `lean/m6-return-separation-2026-11-10` resolves to the same commit, and that there are 4,717 tracked files and 1,514 entries with `--untracked-files=all`; between 18:41:42 and 18:41:44 GMT it found the 4,717 tracked files unchanged against the orchestrating session's list (4,717 OK). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-permitted-data-bridge-2026-11-11` from that commit (the HEAD of `lean/m6-return-separation-2026-11-10`) at 2026-11-11 18:27:01 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-permitted-data-bridge-2026-11-11`, alone in its own command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (65 local branches after it); the milestone's agent ran no branch command. Up to this record, this agent issued no command that read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 2026-11-11 18:43:14 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (112 lines, 6,756 bytes, sha256 786a61f127c8201ff37ac38cc7b03f2eb967ac91f830328fa5407238081db5dd), not retyped.

---

Begin a bounded Lean milestone: the permitted-data bridge and the exact reduction of determination on R to return-data injectivity.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
f0324f70adc8c40aeaea37fc78bef7faf9d6d229.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Target Git operations explicitly at the absolute repository path.

Preserve frozen M6 files, existing definitions and theorem statements, and every evidence archive. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched. Use the pinned toolchain from the correct working directory.

No concrete trajectory or candidate evaluation, synthetic example, Golly run, extraction, empirical validation, push, tag, amendment of earlier commits or Addendum 4 work is authorised.

1. Append the narrow report correction.

Append a labelled correction to
/Users/liamwelsh/Claude/turmite-lean/docs/m6_return_separation_report.md,
preserving its existing bytes.

Correct §0’s “No Lean was written before the append.” Distinguish the agent’s preliminary #check-only probe from implementation of the commissioned modules. Keep the orchestrator’s earlier finite-case probes separately attributed, as already disclosed in the provenance paragraph.

Use verified timestamps where available; otherwise attribute timing to the orchestrator’s review. Do not replace the sentence with an inaccurate universal claim that no proof or Lean probe preceded the append.

2. Define the semantic equality of blank-return data.

Introduce an additive proposition, with a clear name, for arbitrary return indices i and j. It must contain exactly these three equalities:

- visitedIter i blank emptyVisited =
    visitedIter j blank emptyVisited;
- ∀ x, rotorOf (lapIter j blank x) =
    rotorOf (lapIter i blank x);
- stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
    stageRecord (lapIter j blank) (visitedIter j blank emptyVisited).

Keep oddness separate from this relation. Prove its basic symmetry and reflexivity if needed.

This is a semantic relation, not an operational equality test. Preserve the complete stored record, including its dependent N and π fields and existing timestamps.

3. Prove COR-BRIDGE in both directions.

Forward: take two authentic blank returns realising one R, with correct restricted rotor and visitedness oracle pairs that agree pointwise on their entire respective domains. Derive the three equalities of item 2 through the reviewed lookup correctness, extensionality and semantic-record identities.

Do not replace full oracle agreement by agreement on a query footprint. Do not assume equal indices, labels or full symbol fields.

Converse: from the three equalities, construct one common record and one restricted oracle pair correct at both returns. Use the reviewed semantic record and actual-oracle witnesses, transporting correctness through the supplied equalities.

Prove an iff between the semantic relation and existence of such a common authentic package. The bridge itself should require no oddness.

Canonical actual oracles are witnesses inside these semantic proofs. They are not implementations from stored data and must not enter an operational interface.

4. Define the precise injectivity property.

Define a proposition stating:

For every i and j, if both are odd and their data satisfy the relation of item 2, then i = j.

Do not define it using equality of crossing labels or DeterminedByData. Keep its quantifiers independent and its content explicitly about equality of the permitted return data.

5. Prove COR-DET.

Prove that the unchanged DeterminedByData is equivalent to the injectivity property of item 4.

From injectivity to determination:
derive the semantic relation using COR-BRIDGE, obtain equal indices, and conclude equality of the labels at the shared half-edge.

From determination to injectivity:
construct the common authentic package. If the indices differ, order them and apply returns_label_separation. Use the half-edge supplied by that theorem when instantiating DeterminedByData.

This quantifier step is essential: separation is existential in the half-edge. Do not claim that two distinct compatible returns disagree at every half-edge or at any preselected request.

Also prove the negated form:
failure of DeterminedByData is equivalent to existence of an ordered pair i < j of odd blank returns satisfying the semantic relation.

Expose the corresponding conditional witness of a half-edge with different labels. This theorem must not assert that any such pair exists.

6. Connect the reduction to the reviewed recovery results.

Using the existing equivalences, prove separate equivalences between the new injectivity property and:
- DeterminedByFiniteObservations;
- C2EventualRecovery.

Leave all three existing propositions and their definitions unchanged.

State clearly that these are equivalences of properties. Neither injectivity nor determination is established. No algorithm for recovering the return index is constructed, and no M6/M7 residual input is eliminated.

7. Verify, report and stop.

Use additive modules and necessary integration edits, plus the authorised append-only correction.

Before verifier writes, protect all 58 existing archives, including
/Users/liamwelsh/Claude/turmite-lean/docs/m6_return_separation_evidence.

Confirm the baseline:
6,059 signatures, 10,677 kernel records, 501 protected archive files.

Run the established scratch refusal rehearsal, fresh-destination verifier, signature and kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Record every attempt accurately.

Audit especially:
- complete record equality and unchanged timestamps;
- original restricted oracle domains;
- full-function agreement;
- absence of oddness from the bridge;
- independent indices;
- both directions of the common-package equivalence;
- the existential half-edge in return separation;
- both directions of COR-DET and its negation.

Report an obstruction rather than weakening a target silently.

Write a concise report distinguishing the newly kernel-checked reduction from the still-open existence or exclusion of distinct permitted-data collisions.

Commit only authorised paths, without pushing or amending.

Stop before proving or refuting the injectivity property, constructing a collision, formalising duration bounds or convex-corner avoidance, changing C2/replay budgets, resolving U1, integrating recovery into M6/M7, eliminating residual inputs, empirical execution or Addendum 4.
