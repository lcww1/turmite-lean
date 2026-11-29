# M2: an independent kernel inventory, and the case-mode fallback

**Paths and parties.**
- `EV` = `docs/m2_independent_inventory_case_mode_fallback_evidence/`
- `OC` = `EV/orchestrator_checks/`
- `PR` = `EV/process/`
- `RA` = `EV/regression/audit/`
- `RG` = `EV/regression/guard/`

"The parent" means `scripts/verify_parity.sh` and `scripts/plateau_terminal_sliding/KernelAudit.lean` as committed at
`ccf81af0`. "The session" is the orchestrating Claude Fable 5.2 session. "The subagent" is Claude Opus 5.5.

## Summary

At `ccf81af0`, the terminal-sliding evidence check had no source for what the kernel environment requires other than
the two files under test, so changes that kept both files consistent passed. The destination guard's case-mode
fallback also read a failed lookup as an absent entry. The repair adds a verifier-only Lean driver,
`scripts/plateau_terminal_sliding/KernelReference.lean`. The driver derives the required identity stream and transcript
from its own traversal of the live environment and compares both delivered files with them byte for byte (V7). The
repair also makes the guard's lookups three-valued. Controls in isolated copies and on disposable APFS images show the
parent's acceptances and the repair's rejections. Every injected fault is SIMULATED. The one production run passed.
Its fourteen outputs equal those of `ccf81af0` byte for byte, with 36 signatures and 96
declarations; the fixture count is 112.

## 1 The independent inventory

**The defect, reproduced.** In an isolated copy with the production environment fixed, the parent's final block (its
lines 335-576) accepted (exit 0):
- M1, in which one byte of a non-required auxiliary's identity is changed;
- M2, in which a non-required record is omitted from both files, with indices and totals corrected
  (`RA/r_controls_summary_v2.txt`).

At the entry point, the parent's full run printed `verify_parity: PASS` on two states with a LABELLED FAULTY producer:
- X-producer, which leaves `slide_package._proof_1_3` out of both files (95 declarations,
  `RA/logs/20261129T173003Z_parentfull_X-producer.txt`);
- X-producer-b, which writes M1's byte (96, `RA/logs/20261129T173702Z_parentfull_X-producer-b.txt`).

**The repair.** The driver imports the same built terminal-sliding modules. In its own process it enumerates the
environment afresh: every constant whose defining module lies under `TurmiteLean.Highways.PlateauTerminalSliding`,
private and generated ones included. An unproved declaration stops it. It calls `collectAxioms` for each constant and
keeps the established order (`Name.toString`, with `Name.lt` between names that print alike). From this traversal alone
it builds, in memory and in the existing encoding, the identity stream and the transcript that the environment
requires, the count included. Only then does it read the two delivered files and compare each byte for byte.

On agreement it prints one line with the live count; on a difference, an unset variable or an unreadable file it ends
verification with a V7 diagnostic that names the first discrepancy.

The verifier gains one stage line, after the producer's (`EV/verifier_diff.txt`, `EV/kernelreference_new_file_diff.txt`).
These stay unchanged:
- the producer;
- the final block, with V1-V6, byte for byte;
- the 28 targets;
- the allowlist propext, Classical.choice and Quot.sound;
- the abort on a target-module axiom;
- the other five stages.

The driver's independence is of its inputs, not of its implementation: it shares the toolchain, the built modules and
the library functions with the producer.

**The controls**, all on the final version (logs `RA/logs/`, driver outputs `RA/driver_runs/`), are of two kinds:
- DIRECT: the driver run as the verifier's line runs it, with the copy's kernel environment fixed, on labelled copies of
  genuine evidence;
- ENTRY POINT: a full run of `scripts/verify_parity.sh` in the copy.

- **M1** (DIRECT). One byte of record 2's identity is changed: `F1_witness._proof_1_1` becomes the unused `_proof_1_9`;
  count, dependencies and transcript are kept. Rejected: "the first difference at byte offset 1074, in
  record 2"; "The part that differs there is the declaration identity". At the ENTRY POINT, X-producer-b stops at V7
  with the same diagnostic, without PASS (`RA/logs/20261129T173328Z_full_X-producer-b.txt`).
- **M2** (DIRECT). Record 3 is omitted from both files. Rejected: "44033 bytes delivered, 44441 required", with the
  lacked `F1_witness._proof_1_2` named. At the ENTRY POINT, X-producer is rejected at V7: "lacks 1 record(s)", with the
  counts 95 and 96 (`RA/logs/20261129T172627Z_full_X-producer.txt`).
- **M3** (DIRECT). The display name of record 27 is changed in both files, the real identity kept. Rejected at byte
  offset 13212, in record 27: "the text" differs.
- **M4** (DIRECT). Quot.sound replaces propext in record 29, with the printed status agreeing. Rejected at offset 13936,
  in record 29: "the dependency identities" differ. The parent's block accepted both M3 and M4.
- **M5a-c** (DIRECT, in the fixture). The identity fields of the same-display pairs 36/37, 38/39 and 42/43 are
  exchanged. Rejected at offsets 16517, 17160 and 18530 (records 36, 38 and 42): "the declaration identity".
- **M6 and M7** (DIRECT). M6 presents the genuine 96-declaration pair to the fixture environment; M7 presents the
  genuine fixture pair to the production environment. Both rejected: 44441 bytes against 51368, with 16 records lacking
  in M6 and 16 in excess in M7.
- **Both genuine pairs** pass against their own environments: 96 (`RA/logs/20261129T170703Z_prodstage.txt`) and 112
  (`RA/logs/20261129T170720Z_stageall.txt`).
- **E1-E16** (DIRECT). Sixteen further variants, all rejected with V7: among them a truncated stream, a transcript
  changed alone, unset or empty variables, unreadable files, non-UTF-8 bytes, CRLF line ends, a record in excess and
  two records exchanged.
- **The driver's own stop** (DIRECT): in the X-axiom environment it stops with "unproved project declaration".

The commission's three further rejections and the good fixture, all at the ENTRY POINT:
- X-forbidden: the driver passes (98), and V3 rejects `PaperReview.ordinaryName` for `review_forbidden_dependency`.
- X-axiom: the producer aborts on `review_stage_axiom`.
- X-missing: the driver passes (96), and V4 reports `terminal_sliding` missing.
- R-all, the good fixture: PASS. The driver's line shows 112, the scan covers 8 files and the audit 112.

The damaged copies (DIRECT): the previous milestone's 42, rebuilt from this milestone's own runs.
- The final block rejected all 42; the 41 that have a row in the previous results gave the same exit and reason.
- The driver rejected all 42 with V7 (`RA/logs/20261129T174114Z_evidence.txt`).

The fixture retains:
- the names with a line feed, with U+2028 and with the raw guillemet;
- three pairs with identical display spellings;
- `reviewDigits` with a numeric `7` and with a string `7`.

Every batch met all its expectations (`RA/r_controls_summary_v2.txt`).

## 2 The case-mode fallback

**The defect, reproduced.** With the native query made unavailable (SIMULATED), the parent reads EIO or EACCES on the
swapped lookup as case-sensitivity. On the case-insensitive image it therefore accepts the upper-case spelling of the
absent reservation `docs/m6_collision_paper_scratch_archive`. It misreads, both ways, an original entry that vanishes
at its second look. After a failed first lookup it decides from a second entry.

**The rule as placed.**
- (L1) A lookup of an entry of `docs/` has three outcomes: found (with device and inode); absent (ENOENT only); or
  failed (any other error, never read as absent).
- (L2) For the destination's component F and a reserved name N:
  - both found: the same entry exactly when device and inode agree;
  - one found and one absent: different entries;
  - either failed: F is refused exactly when it agrees with N after canonical decomposition and case folding, and the
    refusal names the failed lookup and its error;
  - both absent: the case mode decides.
- (E2, repaired) When the native query does not answer, the first lettered entry is looked up three times: itself,
  case-swapped, and itself again. The mode is unknown if listing fails, if there is no such entry, if the entry is not
  found or changes, or if the swapped lookup fails.
- (E3) Case-sensitive: the names are different. Case-insensitive or unknown: equivalent exactly when fold-equal; under
  the unknown mode the refusal says so.

**The fault scenarios**, all SIMULATED, for the upper-case spelling; each cell reads parent -> repaired (A accepted;
R refused, with its class):
- KNOWN: the name-equivalence refusal;
- UNKNOWN: "the case mode of docs/ could not be established";
- LOOKUP: "the lookup of docs/<entry> failed (EIO)".

| scenario (all SIMULATED) | case-sensitive | case-insensitive |
|---|---|---|
| S0 no fault | A -> A | R KNOWN -> R KNOWN |
| S1, S2 EIO, EACCES on the swapped lookup | A -> R UNKNOWN | A -> R UNKNOWN |
| S3 EIO on the original lookup | R UNKNOWN -> R UNKNOWN | R UNKNOWN -> R UNKNOWN |
| S3b as S3, two lettered entries | A -> R UNKNOWN | R KNOWN -> R UNKNOWN |
| S4 the original gone at its second look | R KNOWN -> R UNKNOWN | A -> R UNKNOWN |
| S5 listing fails | R UNKNOWN -> R UNKNOWN | R UNKNOWN -> R UNKNOWN |
| S6, S7 EIO on docs/F, on docs/N | A -> R LOOKUP | R KNOWN -> R LOOKUP |
| N6, N7 as S6, S7, native query in place | A -> R LOOKUP | R KNOWN -> R LOOKUP |

In every scenario both versions accept the unrelated fresh sibling and refuse the exact reserved spelling as an
archive (`RG/guard_summary_r2.txt`).
- A refusal means: exit 2, an empty standard output, the refusal on standard error, zero tool calls (an empty shim log)
  and the replica unchanged.
- An acceptance means: the destination's chain created with `toolchain.txt`, and the tool shim's log exactly
  `lean --version`, `lake --version`, `lake build`.

**The real APFS controls**, reused for both versions:
- the populated `docs/`: 258 cases, all 80 reservations as root and as child, the archive and alias checks;
- the empty `docs/` and the digit-only `docs/`;
- first runs, and the refusal of a second run and of a child;
- the preserved handling.

Before every run a lookup outside `docs/` established the mode independently; `diskutil` recorded each volume
("Case-sensitive APFS", "APFS").

Totals:
- case-sensitive: 762 runs (381 cases), all met;
- case-insensitive: 758 runs (379 cases), all met.

In the groups that must agree (696 and 692 runs), no outcome or standard error differs between the versions (`RG/cs/`,
`RG/ci/`). Against the first version only S6 and S7 changed: their reason is now LOOKUP (`RG/compare_r1_r2.txt`).

## 3 The production run

The subagent ran the final verifier once on the final sources, into the fresh `EV`, from 17:59:38 to 18:03:18 UTC.
- It exited 0, with the last line `verify_parity: PASS` (`EV/verify_parity_output.txt`; `EV/after_run_checks.py` and
  its output, `EV/after_run_checks_output.txt`).
- All fourteen outputs (the toolchain record, six signature/audit pairs and the identity stream) equal their namesakes
  as committed at `ccf81af0` and in the working tree, by `cmp` and by sha256.
- The statements file holds 36 signature blocks.
- The driver's own line occurs once: "Independent kernel inventory: 96 plateau terminal-sliding declarations; ...".
- The stream, decoded separately:
  - holds 96 records and 96 distinct identities (36 of four components, 60 of five);
  - has the trailer `end 96 232 11663`;
  - holds the 28 targets;
  - depends only on propext (95 records), Quot.sound (94) and Classical.choice (43);
  - is byte-identical to the stage-level stream.
- The fixture count, 112, is from `RA/logs/20261129T170720Z_stageall.txt`.
- Against the previous milestone's captured output, exactly two lines differ: the driver's new line, and "Proof-source
  scan passed for 7 ..." where the previous output reads 6.

The session's check (`OC/fourteen_outputs_check_output.txt`) agrees on the fourteen outputs, the decoded stream, the 36,
the driver's line and the differing lines.

## 4 Preservation

The session's checks:
- The baseline: 7,682 tracked files, 7,001 archive files under 107 directories and the author's 1,514 untracked files
  (`OC/baseline_out.txt`).
- After the placements and the run (`OC/check_after_phase3_output.txt`):
  - 7,681 tracked files are as at the baseline; the other is the placed verifier;
  - all the archive files and the untracked files are unchanged;
  - the toolchain, the lakefile and the manifest are unchanged;
  - no existing Lean source changed, and `KernelAudit.lean` is unchanged.
- By modification time the run wrote the fourteen outputs, rewrote six `scripts/*/TheoremStatements.lean` files without
  changing them, and wrote nothing under `.lake` (`OC/production_run_writes_check_output.txt`).

The subagent's checks:
- `shasum -c` of the tracked list: 7,682 OK after Phase 1 and after Phase 2 (`PR/subagent/state/state_shasum_step6.txt`,
  `PR/subagent/state/state_shasum_r2_step4.txt`).
- After the run: 7,681 of 7,682, and the six rewritten files equal in content (`EV/after_run_checks_output.txt`).

## 5 Limits and unverified claims

- Independence: the driver shares the toolchain, the built modules, `Name.toString`, `Name.lt` and `collectAxioms` with
  the producer. For an imported constant, `collectAxioms` returns the list stored in the built module (the subagent's
  R-1 and R-10, in `PR/subagent/spec_check.txt` and `PR/subagent/spec_check_addendum.txt`). The session confirmed R-10
  (`OC/collectaxioms_source_note.txt`). Which constants have such a stored list was not established.
- F-1, not repaired: the guard's earlier predicates (`os.path.lexists`, `isdir` and `realpath`; `samefile` raises
  instead) still read a failed lookup as "not there". When the destination's own lookup fails, an unrelated destination
  is accepted (S6, N6).
- F-2: the three looks narrow a race, but cannot exclude a rename and restore or the reuse of an inode.
- F-3: on a case-sensitive volume, a hard link under the swapped spelling reads as case-insensitive.
- F-5: under an established mode, a failed lookup of the pair still refuses a fold-equal spelling.
- G-2: with the mode unknown, N absent and F's lookup failed, the refusal gives the LOOKUP reason, not the unknown-mode
  one (`PR/subagent/spec_check_v2.txt`). No control covers that combination, nor both lookups failing at once.
- Every fault of section 2, and the E-fallback group, is SIMULATED. On this host a real APFS volume always answers the
  native query (F-7, `PR/subagent/spec_check.txt`).
- One host, one Python (3.13.12, `PR/subagent/spec_check_v2_facts.txt`), one Lean toolchain (v4.34.1).
- M1 is the subagent's instance of "the reviewed one-byte change".
- No control exercised a panic in the driver; that case rests on reasoning about the code.
- The session did not run the driver, Lean or Lake. What the driver prints rests on the subagent's runs.

## 6 Provenance

**Who decided and wrote what.**
- The session specified R and F, the first faulty producer, the changes G1 to D2 of the second version and the second
  faulty producer.
- The session decided not to repair F-1 and not to take G-2's option.
- The subagent proposed the parent's run on the first faulty producer.
- The subagent wrote the verifier's changes, the driver (three helpers copied from `KernelAudit.lean`), the control
  scripts (some adapted from the previous milestone's) and this report, and made the control runs and the production
  run.
- The session made its own checks and runs (`OC/`, `PR/orchestrator_transcript_audits.txt`).

**The subagent's failures**, with the times logged (`PR/subagent/logs/`):
- a development compile error (15:03:23);
- a script that decoded the UTF-8 verifier as ASCII (15:07:18);
- an unregistered subcommand (15:27:27);
- a wrong expectation of the scan count (15:50:05; re-evaluated, not rerun);
- a development crash and an expected development failure (17:06:35, 17:07:02);
- an unsplit zsh parameter that made a chain do nothing (17:08:22);
- the first after-run check's wrong form (18:04:27; rerun).

Its breaches of the one-call rule:
- three Reads in one message, between 14:35:36 and 14:36:26;
- two Edits in one message (logged 15:26:29);
- two Edits in one message (logged 18:08:58).

**The session's failures**, quoted by item from `PR/briefs/my_failures.txt`:
- 0: both defects "go back to the session's own specifications";
- 1: "a constant of the previous round";
- 2: "an estimate, and wrong";
- 3: "two wrong line references";
- 4: F3's unknown-mode sentence "misstates the reason";
- 5: "The session's labels F1, F2, F3 for the guard's lookup rules", which stood beside the guard's own F;
- 6: "arguments in the wrong order";
- 7: the driver's counts placed under "Phase 1, as I re-checked it myself".

**What is not claimed.** Nothing beyond the outputs named here; nothing for other hosts, file systems or toolchains,
or for faults not injected.
