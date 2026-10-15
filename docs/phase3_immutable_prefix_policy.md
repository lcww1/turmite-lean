# Phase III immutable-prefix reference policy and provenance

**PASS — archive preparation ready for human approval**, issued only together with the matching PASS definitive cold result and external final seal. No archival Git action is authorised.

This new version implements the user's `Codex_Phase3_Immutable_Prefix_Reconciliation.md`, SHA-256 `d43eaf98a8cc4c6bb78ad48155cc7cbb36e39844ef3e060374ec44402299895c`. It authorises archive preparation and one external reference-preservation policy change. It does not approve a commit, tag, new theorem, dynamical bridge or manuscript correction. Both previous BLOCKED attempts remain correct historical observations under the policies then in force. **All 3,417 previous candidate files remain byte-identical**, including their reports, verifiers and baselines; no BLOCKED record is relabelled PASS.

## Authenticated immutable byte boundary

The mathematical reference snapshot is exactly the first **1,593,339 bytes** (offsets 0 through 1,593,338) of `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md`, SHA-256:

`f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`

Its 18,050-line description is provenance, not a rule for locating the boundary in a mutable file. The exact length is authenticated from the **previously captured** record `.lake/phase3_reference_reconciliation/20261015T215741Z/reference_drift_discrepancy.json`, SHA-256 `35a528aac103fba3b9efb01134a3a977e3ce79a64a914fc36f2ffddc11342d39`. That record captured a 1,623,274-byte snapshot and a 29,935-byte suffix after the approved version: **1,623,274 − 29,935 = 1,593,339 bytes**. The second BLOCKED endcap, SHA-256 `e1b1bacd7a51a6b3365ceac1c1e0cd3f9035cf877d289567d1cf2fdfec92f776`, independently retains those captured lengths and prefix hash. The new baseline embeds the exact earlier capture as Base64, verifies its digest and repeats this arithmetic. Thus this length is not inferred from a current line count, a new line-ending conversion or a new whole-file version.

Within the approved snapshot, the original 17,975-line reference occupies **1,583,471 bytes**, SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`. Both this original byte prefix and the approved 1,593,339-byte prefix are validated. The former is used only for compatibility with the old helper's original reference assertion; the larger approved snapshot remains the policy boundary.

## Gate 0: read-only inspection of §12gp

One immutable byte buffer at initial inspection had whole-file SHA-256 `17f395bbd0d968cfd62c598cfc3e1e2d7c2e20837e0e8a866e18f949d1564592`, **1,623,274 bytes**, **18,130 lines**. The approved prefix matched exactly. Its suffix was **29,935 bytes**, SHA-256 `43c2699195e83c6b6552bae2ff32fb8aa28e28871e6bb4c68c5efe974d372005`, beginning with:

`## 12gp. The Lean Phase III results against §§12gm–12gn: dictionary, the dynamical bridge, reconciliation with PROPOSED corrections, and what the kernel-verified infrastructure formalises of the simulation findings (version 1; nothing applied to §§12gm–12gn, nothing promoted; recorded 2026-10-15, 23:07 BST)`

The full 80-line §12gp was read without executing reference-tree code. It presents a dictionary to Lean, a manuscript-side dynamical bridge, proposed numbered corrections, a distinction between existing kernel results and manuscript/empirical material, and possible future work. It explicitly records the uncommitted Phase III state and says its corrections have not been applied. This is consistent with append-only reconciliation provenance; the approved earlier sections are byte-identical.

Its bridge proposition about actual LLRR laps is a **manuscript claim**, not a Lean theorem accepted by this task. Its proposed changes to orbit terminology, factor order, boxes/bins and additivity remain proposals. Its suggested re-analysis and statistical questions remain empirical/future work. The `adjacent_box`/implicit-parameter observation is an **external source-analysis claim**, not an authorisation to fix or alter a declaration; the archived exact kernel type and its hypotheses remain untouched and are audited as they stand. The phrase “committed verification pass” in the suffix does not establish a Phase III Lean commit: this task independently verifies the unchanged Phase II archive HEAD. No mathematical adjudication, bridge proof or promotion to theorem status is performed.

The observed suffix, including §12gp and any later append, is **provenance only**. Its whole-file hash is not adopted as the mathematical reference baseline. It is not included as a manuscript file in the proposed archive.

## Exact policy at every preservation boundary

1. Read `MECHANISM.md` once into an immutable byte buffer. Require length at least 1,593,339 and hash exactly that fixed byte prefix. Validate the authenticated original prefix as well.
2. Derive whole-file hash, byte/line counts, suffix hash/length and headings from that **same buffer**. These values are logged as observations, not mathematical assumptions. The whole-file digest may change between gates.
3. Permit arbitrary append-only suffix growth. An observation must extend the previously observed byte sequence, checked by its recorded length and hash. This is an append-only provenance condition, not promotion of that suffix into the mathematical baseline. `--prior-result` carries the provenance chain between warm/preliminary/definitive operations; seal takes the last observation from its passed cold result. Truncation or rewriting of an already observed suffix is also rejected as non-append-only evolution.
4. Keep the five other designated reference files at their exact existing whole-file hashes. No prefix exception applies to them or to any accepted/project/payload file.
5. Recheck before and after warm/cold/seal operations, including the final gate. No reference-tree writes, scripts, caches, metadata or locks are permitted.

| Fixed reference | Exact SHA-256 |
|---|---|
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | `2ea5f1b421e0ea4f992c4d86cecab90de7caa1fe8f5f19267ba806089b47365d` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | `78c92fd2df6914af80406323420c8a87e948b8637faa1bca0397da607f090db2` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | `9e94a7767bb2a1df218fe03af463b6052f60b375b01fa27a05f148efc2cb791c` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | `5c55985b1c62daf79366754d40be992275382c39285e950f9afd8db07a300995` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | `108cc453e578e690330b3fde145866814c2123d8c05c062f4696616795ac2c13` |

The new observer's 11 in-memory tests accept the exact approved snapshot and suffix growth, and reject approved-prefix truncation/replacement/byte edits/insertion/deletion and observed-suffix truncation/rewriting. No test modifies a reference file. All tests passed in the warm run; they are repeated in cold/seal modes. No mathematical source or theorem is tested by assuming the desired conclusion.

## Compatibility with the frozen verifier — changed semantics stated explicitly

The frozen `verify_D5b5.py`, `verify_D5b1.py`, all historical preservation manifests and both old reconciliation records remain unchanged. The new observer imports the accepted S4 verifier and calls its original `main`. At each historical preservation call, the outer observer first performs its full project/Git/immutable-prefix checks. It then temporarily intercepts `verify_D5b1.sha` **only for the exact external MECHANISM path** and supplies the original 1,583,471-byte snapshot digest derived from that same already validated buffer. Every other hash request calls the original function. The interception is restored in a `finally` clause.

Therefore the historical assertion for the manuscript no longer means “the living whole file equals the old file”. It means “the authenticated original reference snapshot is preserved inside the approved immutable prefix”. That whole-file assertion's semantics are intentionally replaced for this one external path; we do **not** claim it still checks the current full file unchanged. The independent larger-prefix check, append-only provenance checks and five other exact reference checks replace that external obligation. All historical mathematical/kernel/Git/archived-blob/payload/whitespace checks still execute, and all 3,417 prior file hashes are enforced independently.

The new [baseline](phase3_immutable_prefix_evidence/input_baseline.json), SHA-256 `4f9c356e0842aeb7a65fd9c94897b33d576555855f5e288b21d01e71fee2c39c`, and [observer](../scripts/phase3/verify_immutable_prefix.py), SHA-256 `3d144406821a5adbf2930093cd7d7af7e7e753f9fb96082c8b110acee9de2b3b`, are new versioned files. No previously accepted reconciliation file was edited, so no old/new same-path hash exception is needed. Their exact old predecessor file hashes and all new candidate hashes are in the new manifest/baseline. There is no global bypass or automatic baseline adoption.

## Boundaries

The existing finite results retain their hypotheses: termination, explicit Γ and STAR where used, and appropriate outside-F agreement. No LLRR selector, STAR/termination theorem for a walker, origin/Born/Lost identification, planar Jordan/chord closure, general old-owner geometry or scaling theorem is newly certified. Continuous embeddings and filled rectangles are not substituted for supporting-cell boxes. Full-port orbit pairs, native interval orbits, interaction blocks, final curves, support enlargement, diameter change and threshold crossing retain their distinct meanings.

Codex performed only reads in `vant-hunts` and `Turmites`, with no script execution there. The preservation inventory is exact for the six designated references and project files; it is not an unsupported claim to have hashed both entire external trees. The [preparation report](phase3_archive_preparation_immutable_prefix.md), [manifest](phase3_archive_staging_manifest_immutable_prefix.md), [readiness record](phase3_archive_readiness_immutable_prefix.md) and [message proposals](phase3_archive_messages_immutable_prefix.md) define the review package.
