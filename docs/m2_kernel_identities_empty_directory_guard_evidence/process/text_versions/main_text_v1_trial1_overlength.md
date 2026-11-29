# M2: kernel declaration identities and the empty-directory guard of the verifier

## Summary
This milestone repairs two defects of `scripts/verify_parity.sh` at `06fc1f00`. The terminal-sliding audit read
declaration names out of the display transcript, so genuine names printing with a line feed, a U+2028 or a raw `»`
and a space were rejected, and distinct names printing alike were conflated. The inventory now also writes a stream
of `Lean.Name` identities, against which the verifier checks identities and the transcript's bytes. The destination
guard counted a `docs/` without a lettered entry as folding letter case, refusing a fresh case-distinct sibling on a
case-sensitive volume; it now establishes the case mode of `docs/` and, where it cannot, refuses spellings that agree
after case folding. Every control met its expectations on the final versions. The one production run passed; its
thirteen historical outputs are byte-identical to those committed at `06fc1f00`, and its stream holds 96 distinct
identities.

Evidence paths below are relative to `docs/m2_kernel_identities_empty_directory_guard_evidence/`.

## 1 Kernel identities
Every figure in this section is from the logs of record in `regression/audit/logs/`.

### The defect, reproduced at `06fc1f00`
Three genuine declarations were compiled in an isolated copy of the repository (components root first; U+000A is
the line feed):

| Declaration | Components | Parent's rejection |
|---|---|---|
| private theorem, quoted name with an actual line feed | `_private`, `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, `Terminal`, the number 0, `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, `review line` U+000A `feed` | V1 |
| the same with U+2028 | as above, last `review line` U+2028 `separator` | V1 |
| theorem added through the kernel by a fixture metaprogram | `TurmiteLean`, `Highways`, `PlateauTerminalSliding`, and one string: `review`, U+00BB, a space, `anchor` | V2 |

The parent printed each record with the character raw (the last one as `…review» anchor`, since `Name.toString` writes
a component that holds `»` unescaped). It rejected the first two with `V1: not one complete audit record:
"'_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways.PlateauTerminalSliding.«review
line"` (Python's `splitlines` cuts at the line feed and at U+2028) and the third with `V2: not a name as Lean prints
it (white space only inside an escaped identifier)`. At stage level its own final check block, extracted byte for
byte, exited 1 each time; at its entry point, one full run each (208.0, 211.6 and 215.2 s), the parent
verifier ended with exit 1, never printing `verify_parity: PASS`, the same line last on its standard error.

### The repair
`scripts/plateau_terminal_sliding/KernelAudit.lean` keeps its selection by defining module, its order (by
`Name.toString`, with `Name.lt` deciding between different names that print alike) and its abort on an axiom-level
constant. For each constant it builds the record's text once, logs exactly that text, and appends a record to a
stream that it writes to the path in `TURMITE_LEAN_KERNEL_IDENTITIES`; the verifier passes
`plateau_terminal_sliding_kernel_identities.txt`, a fourteenth file of the evidence folder. A name is its number of
components followed, root first, by `/s:` and the lower-case hexadecimal of a string component's UTF-8 bytes or `/n:`
and a numeric component's decimal, so no character of a name can reach a separator. A record is
`D i NAME d DEP_1 … DEP_d TEXT`, its text in the same hexadecimal, between a header stating N and a trailer stating N,
the sum of the d and the sum of the text bytes.

The verifier reads both files as bytes and never takes a name from display text:

- V1: the stream is well formed and complete (printable ASCII and LF, header, N ≥ 1, indices 0 … N−1, every field by
  its grammar, valid UTF-8, the trailer's totals);
- V2: the declaration identities are pairwise different;
- V3: every dependency is one of the identities `propext`, `Classical.choice`, `Quot.sound`, none twice in a record;
- V4: each of the 28 required targets is a record's four-component identity;
- V5: the transcript is, byte for byte, the records' texts, each followed by one LF;
- V6: each text's status is the one that its dependency identities determine.

The commission's simplest option, a check of `Lean.Name` values inside the traversal, was not added: the checks of
damaged evidence need the second channel anyway, the allowlist and the targets would exist in two languages, and V3
and V4 could no longer be reached by a genuine run.

### The controls (final versions)
- Each declaration once: with every good fixture in one state the full entry point passed (207.6 s); the
  stream holds N = 112, 112 distinct identities, exactly the constants that an inspection script selects by defining
  module; the 96 production records keep their text and order; 37 statement blocks (the 36 and the public
  fixture's); the other eleven outputs byte-identical to `06fc1f00`'s.
- Same display, different names: three pairs print byte-identically and are two identities each: one component
  `review.twin»` against `review`, `twin»`; `review.mark`, `x✝` against `review`, `mark`, `x✝`; and `reviewHidden`,
  the number 7, `y✝` against `reviewHidden`, the string `7`, `y✝` (U+271D switches `Name.toString`'s escaping off).
- Numeric against string: `reviewDigits` with the number 7 (`n:7`) and with the string `7` (`s:37`) are two
  identities; all 350 names of the fixture-run stream decode and re-encode to their own text.
- Reused controls: an ordinary private theorem; a private definition whose generated `_proof_1` and `_proof_2` are
  audited; the public `PaperReview.ordinaryName`, proved by the line-feed theorem; and
  `TurmiteLean.Highways.PlateauTerminalSliding.review_foreign`, defined outside the target modules, absent.
- Forbidden dependency through an awkward name: an axiom outside the target modules proves the line-feed theorem:
  V3 at record 0, `'PaperReview.ordinaryName' depends on axioms: [review_forbidden_dependency]`, exit 1, no PASS;
  with that record removed from both files, V3 at the line-feed theorem.
- Target-module axiom: the traversal aborts; `Unproved project declaration:
  TurmiteLean.Highways.PlateauTerminalSliding.review_stage_axiom` stands in the evidence transcript (lean prints
  errors on standard output, which the stage redirects); exit 1, no stream.
- Missing target: `terminal_sliding` renamed in the copy: `V4: required target missing from the audit:
  TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding`, exit 1.
- Duplicate and damaged evidence, on 42 labelled copies of genuine output, each rejected as intended: seven
  transcript damages (cut inside a record, last record removed, a record appended, duplicated, two swapped, one byte
  changed, empty) each fail V5; a stream record removed or duplicated, a wrong index, header count or trailer total, a
  missing trailer or text after it, a missing final LF, a CR, an empty line, a non-ASCII byte, upper-case or odd-length
  hex, hex that is not UTF-8, a leading zero, a wrong component count, an empty file, N = 0 and a missing file fail
  V1; the removal and the duplicate with indices and totals adjusted fail V5 and V2; a dependency outside the three
  (`sorryAx`; a one-component `Classical.choice`) or twice fails V3; a declaration identity twice fails V2;
  dependency fields that contradict the status fail V6; a required target removed from both files fails V4. On
  production-only copies the parent's block accepted a cut, an extended, a reordered and a byte-edited transcript.
- Production sources at stage level: the transcript byte-identical to `06fc1f00`'s, N = 96, and the inventory run
  by hand without the variable prints the same transcript and writes no stream.

## 2 The destination guard
Every figure in this section is from `regression/guard/` (per mode: `guard_log.txt`, `guard_results.json`,
`diskutil_info.txt`, `hdiutil_log.txt`; both modes: `guard_summary.txt`).

### The defect, reproduced
On a disposable case-sensitive APFS image, with the reservation absent and `docs/` first genuinely empty and then
holding only `20261128/`, the parent refused `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE` and its new child as names that
"would name the same entry of docs/ as the reserved archive name docs/m6_collision_paper_scratch_archive": its
`docs_folds()` counts a `docs/` without a lettered entry as folding.

### The rule
For F, the destination's component directly beneath `docs/`, and a reserved name N spelled differently: when neither
`docs/F` nor `docs/N` exists, the case mode of `docs/` decides, by read-only queries only. E1: on Darwin,
`pathconf` of the resolved `docs/` with `_PC_CASE_SENSITIVE` (the symbolic key where the host Python has it, else 11):
above 0 case-sensitive, exactly 0 case-insensitive, anything else not established. E2: otherwise the documented lookup
of the first lettered entry with its letters' case swapped; no usable entry leaves the mode unknown. E3:
case-sensitive, different names; case-insensitive, the same entry exactly when they agree after canonical
decomposition and Unicode case folding; unknown, that comparison refuses, and the refusal says that the case mode of
`docs/` could not be established. Everything before this block, and the message in a known mode, is the parent's.

### Outcomes (parent → repaired; R refused, A accepted; reservation absent)
| Destination (root, and a new child) | CS, `docs/` empty | CS, `docs/20261128/` only | CI, empty | CI, digit-only |
|---|---|---|---|---|
| `docs/m6_collision_paper_scratch_archive` | R → R | R → R | R → R | R → R |
| `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE` | R → A | R → A | R → R | R → R |
| `docs/parity_certificate_evidence` | R → R | R → R | R → R | R → R |
| `docs/PARITY_CERTIFICATE_EVIDENCE` | R → A | R → A | R → R | R → R |
| an unrelated fresh destination | A → A | A → A | A → A | A → A |

The two images were made by the control script (`hdiutil create -size 64m`, attached with `-nobrowse`, detached at the
end); `diskutil info` printed `File System Personality:   Case-sensitive APFS` and `File System Personality:   APFS`.
Before every run the script looked up an entry outside `docs/` with its letter case swapped and listed `docs/`; the
lookup gave the image's own mode before each of the 669 and 665 runs. A refusal counted only with
exit 2, its message, an empty tool log and an unchanged replica; an acceptance only with exit 97 from the `lake build`
shim, the destination holding `toolchain.txt` and nothing else created.

Totals: case-sensitive, 669 verifier runs, 390 expectations met, 0 not met; case-insensitive, 665 runs, 386 met, 0 not
met. Retained protections: the previous
milestone's 258 cases (all 80 reservations, archive identity and markers, existing destinations, dangling links,
confinement under `docs/`, the lifecycles), 516 runs per mode, give the same outcome and standard error in both
versions; 19 preserved-handling cases per mode the same; the lifecycles from the empty and the digit-only `docs/` accept
a fresh destination and then refuse it, its child and a deeper child.

SIMULATED: with a `python3` shim first on `PATH` that makes `pathconf` raise, return −1, or `sys.platform` read
`linux`, the repaired script on an empty or digit-only `docs/` refused the upper-case spelling in both modes with "the
case mode of docs/ could not be established" and accepted an unrelated destination; with one lettered entry the
lookup decided as the real mode does (27 runs per mode, all as expected).

## 3 The production run
Every figure here is from `verify_parity_output.txt` and `after_run_checks_output.txt`. The repaired verifier ran
once, with the repository as the project, into this fresh folder, under `nice -n 19`: started 00:41:36 UTC on
2026-11-29, ended 00:45:12 UTC, exit 0, last line `verify_parity: PASS`. Its output (1,181 lines, 258 of them
`Compiled …`, none holding `warning` or `error`) is byte-identical to the previous milestone's. The folder holds
exactly fourteen files. Each of the thirteen historical outputs, the toolchain record and the six signature/audit
pairs, is byte-identical (`cmp`, equal sha256) to its namesake in
`docs/m2_audit_names_guard_identity_anchor_e_evidence/`, both as committed at `06fc1f00` and in the working tree.
`plateau_terminal_sliding_theorem_statements.txt` holds 36 signature blocks. The 96 was counted from the stream by
that script's own decoder, not from the verifier's lines: N = 96, 96 distinct identities, the trailer
`end 96 232 11663` true, the 28 targets present as four-component identities, the dependencies `propext` (95
records), `Quot.sound` (94) and `Classical.choice` (43), the transcript exactly the records' texts. The stream is
byte-identical to the stage-level stream of the same sources (sha256 `1a30309b…`).

## 4 Preservation
After the run, `after_run_checks.py` recomputed every entry of the list of the 7,332 tracked files taken before this
milestone began: 7,330 are equal, and the two that differ are the two placed scripts (`shasum -a 256 -c` of the same
list agrees: `process/subagent/after_run_shasum_check.txt`). Six tracked files carry a modification time at or after
the run's start (to the second), each with its content equal to its entry: `TheoremStatements.lean` in `scripts/`
under `highways`, `parity`, `plateau`, `plateau_first_contact`, `plateau_separation` and
`plateau_terminal_sliding`, modified between 00:44:20 and 00:45:06 UTC. The status held the 18 entries of the start,
the two placed scripts as modified and this evidence folder as untracked; nothing was staged. By the subagent's
logs, its only commands that changed the repository were the two placements and the one run.
The orchestrating session's own figures (the 6,653 tracked archive paths and the untracked-file digest) are its own
and are not restated here.

## 5 Limits and unverified claims
- S-2: V6 binds a text's status to its dependency identities, not the name between the quotes to the declaration's
  identity; a byte changed inside a display name in both files alike would pass (closing it would mean a second
  rendering of `Name.toString` in Python).
- S-3: a record that is not a required target, removed from both files with indices and totals adjusted, would pass:
  the verifier has no independent count (the 96 is compared with `06fc1f00` here, not by the verifier).
- S-8: on a case-insensitive `docs/` the comparison (canonical decomposition, then Unicode case folding) is the
  parent's, said to over-protect only; it was not checked against APFS's own folding tables.
- S-10: the fallback reads any failed case-swapped lookup as case-sensitive; within one directory that needs a race.
- S-11: the fallback and the unknown mode cannot be reached by a real APFS volume on this host; they were exercised
  SIMULATED only.
- S-12: an axiom in a target module stops the traversal; its reason stands only in the evidence transcript, and the
  verifier ends with exit 1 and an empty standard error, as at `06fc1f00`.
- Not run: any host other than this Mac (macOS, APFS); any Python other than 3.13.12; any Lean other than the pinned
  v4.34.1.

## 6 Provenance
The author issued the commission. The specifications K (the stream, its encoding, V1 to V6) and E (E1 to E3) are the
orchestrating session's (Claude Fable 5.2); the subagent (Claude Opus 5.5) checked them before implementing
(`process/subagent/spec_check_v2.txt`: nothing unsound) and wrote every changed line of both files and every control
script, and made every control run and the production run reported here. The session read both diffs, ran its own reader of the two streams and its own guard sample (40
runs on its own two images), and decided the two wording changes of the second versions and the three full parent
runs.

Failures, by party. The subagent's, from its logs (`process/failures_and_reruns.txt`): F-1 (22:50:27 UTC on
2026-11-28: a `grep -c` ended a command chain with exit 1; rerun); F-2 (23:12:45: a printf-built pattern miscounted TAB
and CR; superseded by a byte count); F-3 (00:03:53 on 2026-11-29: a diff counter dropped removed Lean comment lines, so
one side of the comment-only check of the inventory's v1-to-v2 diff was vacuous; redone by parsing the diff);
F-4 (00:26:16: a frozen check file says the previous controls named an auxiliary `proof_1`; they did not, the
expectation was the subagent's); B-1 (23:46:35: the Edit tool stored a typed backslash-u escape as U+2028 in a
scratch text; corrected under a new name); B-2 (00:07:19: one message carried three Edit calls on a scratch script);
B-3 (between 00:26:23 and 00:30:01: one Bash command, an `echo` into `/dev/null`, sent while a background run was in
progress); B-4 (during the last full run: two typed escapes stored as characters in the word-count script, corrected
before it ran); B-5 (its last message before a context compaction, sent while it waited for the production run's
notice, carried two Edit calls on a scratch draft); the compaction itself is logged as C-1. The harness moved four
of the subagent's foreground full runs of the first phase to the background (H-2 to H-5); none was polled. It also
displayed another project's notes and memory index, at the start and after the compaction (H-1, H-6); the subagent
acted on neither. The session's, quoted from its list:
both defects "came from the session's own decisions in the previous one"; its first brief "required every full
verifier run in the FOREGROUND", which the harness does not allow past 180 s; its first brief allowed the parent's
rejections at stage level only, so the full parent runs were added; its audit script first carried the previous
milestone's scratch prefix ("No consequence").

Not claimed: the repair of anything but these two defects; any property of the research sources beyond the audit and
the signatures that the verifier writes; that the fallback and the unknown mode were seen on a real volume.
