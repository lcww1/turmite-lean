# Brief — M2: F2 and F3 in Lean — Phase 2 (the focused driver, its controls, the repository build)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/psf_inputs_open/brief_psf.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase, with the changes stated here. This brief is `P2/brief_psf_phase2.md`, where
`P2` = `SP/psf_inputs_phase2` (read-only). The commission (`OPEN/commission_psf.txt`) wins over both briefs; tell me
where they differ. Nothing here authorises a push, a tag, an amend, a change of an existing file, a run of
`scripts/verify_parity.sh`, a file under `docs/`, staging, a commit, or any network use.

## 1. What I did with your Phase 1 hand-back (so that you know what stands)
- **The two modules stand as they are and are now FROZEN**: `MaskArcs.lean` 197 lines, 13,553 bytes, sha256
  `b482ba4df0f542cccd16545c3819add5d2b23370ab1b9fcbb7286396ffe1ee06`; `SlideFailure.lean` 120 lines, 8,259 bytes,
  sha256 `c3048b6e518cddc8ae1b5b59e37981f47f377a86572e61cc008530560c4218c4`. I read both in full. Do not edit them. If
  you now see a reason to change one, STOP and say so (my independent check has started on these bytes).
- My own conformance run (my generator, my file, 20:01:19 to 20:01:22 GMT): the three `example`s are accepted; in
  that environment the TARGETS print `Parity.blank` too, and each theorem's printed type equals the printed target
  (compared by script after joining lines and collapsing white space; every leading binder is round in both); the
  axioms are `propext`, `Classical.choice`, `Quot.sound` for each. So the printing
  difference you noticed is an effect of the larger import set and not of the statements. It is settled; **do not
  investigate it further and do not run the refused command or anything that stands in for it** (rule 12). The
  refused command broke no rule of my brief (rule 7 allows wildcards under `TurmiteLean/Highways/`); you stopped as
  rule 12 says. Rule 12 stays exactly as written.
- Steps 4 to 6 of Phase 1 were not run. Step 6 (state) I ran myself after your hand-back: 19 status entries (the
  author's 17, the verbatim record, `?? TurmiteLean/Highways/PlateauSlideFailure/`), nothing staged, all 8,136
  tracked, 7,452 archive and 1,514 untracked baseline files unchanged. Steps 4 (inventory) and 5 (scan) are replaced
  by the driver of this phase: do not run them separately.
- Two faults of my first brief, which you reported correctly: its steps 2 and 3 wrote `lake env lean` commands with
  relative paths against rule 1 (absolute paths are right, as you used); and `OPEN/session_checks` (my baseline
  output) was not mentioned (you need nothing from it).
- Your two messages with two tool calls and your two commands with relative repository paths are confirmed by my
  script audit of your record (63 tool calls). The same audit shows one error-flagged result (the refused command)
  and counts no command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no
  `rm`, no Python without `-I`, and no Read of a closed module. Rule 2 from here on: count before you send.
- My independent check (the exporter and nanoda on a fresh build of an isolated snapshot of these bytes) has run
  while you were idle; its inventory by defining module finds 18 constants in the two modules, all theorems: your 3
  public theorems, your 3 private helpers and 12 auxiliaries named `<a theorem's name>._proof_1_k` (MaskArcs 11,
  SlideFailure 7). I tell you so that you can recognise a disagreement: if your driver's inventory differs from
  this, do not adjust anything to match — report the difference.

## 2. The task of this phase
The commission: "Keep the accepted verifier and its drivers intact. Use a separate focused driver for the new
declarations." and "Inventory every new declaration by defining module, including private and generated auxiliaries,
with exact kernel identities and axiom dependencies. Use the established foundation allowlist (propext,
Classical.choice, Quot.sound). Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts." and "Build
the new modules explicitly and run the repository build with the pinned toolchain."

You write the focused driver as FOUR NEW FILES in ONE NEW directory `REPO/scripts/plateau_slide_failure/`, run it
into scratch destinations, test its checker with controls in scratch, and run the repository build once. You do NOT
run `scripts/verify_parity.sh` (its one run is Phase 3), you create nothing under `docs/`, you change no existing
file. The driver's run of record is also Phase 3.

### Additional reading allowed in this phase (rule 8 extended; read-only)
`REPO/scripts/verify_parity.sh` (never run it): its lines 363 to 373 (how the terminal-sliding stage calls its
drivers) and 496 to 603 (the scan and the checks V1 to V6 of the identity stream) are the MODEL for the checker; and
the four files of `REPO/scripts/plateau_terminal_sliding/` (`KernelAudit.lean` is the model for the inventory). Read
nothing else under `scripts/`, nothing under `docs/` beyond rule 8. No exploratory search over the Lean sources is
needed in this phase: do none.

### D4 The four files (exact names)
1. `KernelAudit.lean` — imports `TurmiteLean.Highways.PlateauSlideFailure.MaskArcs`,
   `TurmiteLean.Highways.PlateauSlideFailure.SlideFailure` and `Lean`. One traversal, as in the model: every constant
   of the environment whose DEFINING MODULE has the prefix `TurmiteLean.Highways.PlateauSlideFailure` (decided by
   `env.getModuleIdxFor?`, never by the spelling of a name), sorted as the model sorts; a constant that is an
   axiom-level declaration (`.axiomInfo`) aborts with an error. For each constant it builds the record text once and
   logs exactly that text (the transcript), and it writes, when the environment variables name files:
   - `TURMITE_LEAN_KERNEL_IDENTITIES`: the identity stream in the model's format, byte for byte the same grammar,
     with the header `turmite-lean-kernel-identities 1 plateau_slide_failure N` (take the three encoding helpers from
     the model unchanged);
   - `TURMITE_LEAN_KERNEL_DECLARATIONS`: a table, one line per record in the same order:
     `I i KIND MODULE NAME`, single spaces, LF-terminated, where `i` is the record index, `KIND` one of `thm`, `def`,
     `opaque`, `quot`, `inductive`, `ctor`, `rec` (an `axiom` never gets here), `MODULE` the defining module encoded
     like a name of the stream, `NAME` the constant's identity encoded as in the stream; first line
     `turmite-lean-kernel-declarations 1 plateau_slide_failure N`, last line `end N`.
   Beyond the abort it judges nothing. It uses `run_cmd` as the model does and no `#eval` or `#reduce`.
2. `TheoremStatements.lean` — imports the two modules; exactly three lines
   `#check @TurmiteLean.Highways.PlateauSlideFailure.<name>` for `returnMask_arcs_before_firstSinglePass`,
   `two_step_slide_fails_iff`, `two_step_slide_fails_iff_of_lt`, in this order; a one-line comment; nothing generated.
3. `check_outputs.py` — Python 3, standard library only, run as `python3 -I`; it starts no process and writes
   nothing. Two subcommands:
   - `scan --module FILE... --driver FILE...`: each file is given WITH ITS ROLE on the command line (no guessing from
     a path) and is read as text; a Lean MODULE must not match
     `\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b` (as the model, comments included), nor `#eval`,
     `#reduce`, `run_cmd`, `set_option`, nor a line that starts (after optional white space and optional
     `private`/`noncomputable`/`protected`/an `@[...]` prefix) with one of the declaration or command words
     `instance`, `attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`, `partial`, `initialize`, `export`,
     `def`, `abbrev`, `structure`, `inductive`, `class` (the two modules declare theorems only; a definition would
     widen the surface silently) — this line-start test, and only it, applies to the text OUTSIDE comments
     (`/- ... -/` blocks, nested ones included, and `--` line comments), so that a docstring line that happens to
     begin with such a word is not a hit; the token tests apply to the whole text, comments included; a DRIVER file (`KernelAudit.lean`, `TheoremStatements.lean`) must not match
     `\b(sorry|admit|native_decide|unsafe|implemented_by)\b` nor `#eval|#reduce`, and only `KernelAudit.lean` may
     hold the word `axiom` (the model's exception: it names the kind in order to reject it). Exit 1 with the file,
     the line number and the token on the first hit of each file.
   - `check DIR MODULE_SOURCE_DIR`: reads `DIR/plateau_slide_failure_kernel_identities.txt`,
     `DIR/plateau_slide_failure_kernel_axiom_audit.txt`, `DIR/plateau_slide_failure_kernel_declarations.txt`,
     `DIR/plateau_slide_failure_theorem_statements.txt` as BYTES and the file NAMES `*.lean` of `MODULE_SOURCE_DIR`.
     It checks, each failure with a labelled diagnostic and exit 1:
     - W1 to W6 = the model's V1 to V6 with the tag `plateau_slide_failure` (re-implement; do not import, source or
       call the verifier), the required targets of W4 being exactly the three four-component identities
       `TurmiteLean.Highways.PlateauSlideFailure.<name>`;
     - W7 the declarations table is well formed (same strictness as V1), has the same N, and its row i carries the
       same identity as record i of the stream;
     - W8 every `MODULE` is `TurmiteLean.Highways.PlateauSlideFailure.<M>` with `<M>.lean` a file of
       `MODULE_SOURCE_DIR`, and conversely every `*.lean` file there is the module of at least one row (a module
       that the audit did not reach fails);
     - W9 the SURFACE: every record is exactly one of (a) one of the three required targets, with kind `thm`;
       (b) a private declaration of the namespace: the identity is `_private`, then the components of its defining
       module, then the numeric component 0, then `TurmiteLean`, `Highways`, `PlateauSlideFailure` and ONE short
       name; (c) a generated auxiliary: an identity that extends the identity of an (a) or (b) record by one or more
       further components. Anything else — a fourth public declaration, a name outside the namespace, an
       inconsistent private prefix — fails with the record's text. Kinds: `thm` or `def` only (a `def` is reported
       in the summary; any other kind fails);
     - W10 the signatures file: UTF-8, and exactly three signature blocks, one per required target, in the driver's
       order (a block starts at a line beginning with the target's full name, with or without a leading `@`; decide
       the exact test from what Lean prints and say what you chose).
     On success it prints exactly these lines (numbers filled in):
     `Kernel dependency audit passed for N plateau slide-failure declarations: 3 public theorems, P private declarations, A generated auxiliaries.`
     `Declarations by defining module: MaskArcs n1, SlideFailure n2.`
     `Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.`
     `Signatures captured for 3 public theorems.`
4. `verify_plateau_slide_failure.sh` — POSIX `sh`, `set -eu`, to be run from the repository root as
   `EVIDENCE=<destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`. In this order:
   (i) refuse (exit 2, a message on stderr, nothing created) unless `EVIDENCE` is set and non-empty, the working
   directory holds `lakefile.toml` and `lean-toolchain`, and the destination's parent is an existing directory;
   (ii) `mkdir "$EVIDENCE"` WITHOUT `-p`: the atomic freshness test — an existing entry of any kind (a file, a
   directory, a link, a spelling that the volume folds onto an existing name) makes it fail, and then the script
   exits 2 having written nothing; (iii) the toolchain: `lean-toolchain` must read `leanprover/lean4:v4.34.1` and
   `lake env lean --version` is written to `$EVIDENCE/toolchain.txt` and must contain `version 4.34.1`;
   (iv) `lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs TurmiteLean.Highways.PlateauSlideFailure.SlideFailure`
   (the explicit build of the new modules); (v) for every `*.lean` of `TurmiteLean/Highways/PlateauSlideFailure`, in
   sorted order: `lake env lean <file>` and a line `Compiled <file>`; (vi) the scan: `python3 -I
   scripts/plateau_slide_failure/check_outputs.py scan` with those module files as modules and the two driver files
   as drivers, then a line
   `Proof-source scan passed for M plateau slide-failure Lean modules and 2 driver files.`; (vii) the audit
   (`lake env lean scripts/plateau_slide_failure/KernelAudit.lean` with the two variables naming
   `$EVIDENCE/plateau_slide_failure_kernel_identities.txt` and `$EVIDENCE/plateau_slide_failure_kernel_declarations.txt`,
   stdout — the transcript — to `$EVIDENCE/plateau_slide_failure_kernel_axiom_audit.txt`); (viii) the signatures (`TheoremStatements.lean`, stdout
   to `$EVIDENCE/plateau_slide_failure_theorem_statements.txt`); (ix) `check_outputs.py check "$EVIDENCE"
   TurmiteLean/Highways/PlateauSlideFailure`; (x) the last line `verify_plateau_slide_failure: PASS`. Any failing
   step ends the script with a non-zero status before PASS; a destination created by a failed run stays (a rerun
   needs a new destination: say so in the script's header comment). It writes NOTHING in the repository outside
   `$EVIDENCE` except what `lake build` writes under `.lake/` (ignored by git); unlike the accepted verifier it
   regenerates no source file. It does not call, source or read `scripts/verify_parity.sh`. The header comment says
   in plain words what the script does and does not establish: it audits the new declarations only; the inherited
   stages are the accepted verifier's; the Lean traversal and the checker read the same environment and toolchain
   (an independent check is the separate exporter and nanoda audit).
   The destination then holds exactly five files: `toolchain.txt` and the four `plateau_slide_failure_*` files.

New files are created ONCE, mode 644, no executable bit (the accepted scripts have none; they are run through `sh`
and `python3`). While you develop them you may edit your own new files in place (rule 11); when you hand back they
are final for my review.

### Steps
0. Preflight, read-only: `date -u`; HEAD (`efe781ad...`), branch, unfiltered status (19 entries as in section 1),
   nothing staged; `shasum -a 256` of the two modules (the two digests of section 1). Log the clock. If a digest
   differs: STOP.
1. Read the model passages. Write the four files.
2. Development run: `EVIDENCE=<A>/dev_evidence_1` (an absolute scratch path; `A` exists), the command itself
   redirecting stdout and stderr to `A/dev_run_1.txt`, `nice -n 19`, with the exit status and `date -u` appended by
   the same command line. Inside the driver's own files repository-relative paths are right (the script runs from
   the repository root, as the accepted verifier does); YOUR command that starts it still begins with the one `cd`
   of rule 1 and names the script and the destination by absolute paths. If it may exceed two minutes, use the background option (rule 9). A failed run gets a new
   destination name (`dev_evidence_2`, ...): log each in `A/failures.txt`. Keep every run's output.
3. From the final successful development run report the INVENTORY: N, P, A; the count per defining module; and the
   complete list of declarations (index, kind, module, name as the transcript prints it). This replaces step 4 of
   Phase 1.
4. Controls, all in scratch under `A/controls/` on COPIES (the development destination is never modified). Each
   control is one invocation of `check_outputs.py`; for each, record the command, the exit status and the first line
   of the diagnostic in `A/controls/results.txt`. Required (name them C1 to C14; add what you think is missing):
   - C1 the genuine copy passes `check`;
   - C2 one hex digit of one record's text changed in the stream (W5);
   - C3 one dependency of one record replaced by the identity of `sorryAx`, text and totals made consistent (W3);
   - C4 one required target's record removed from the stream, the transcript and the table together, indices and
     totals made consistent (W4);
   - C5 a record added, consistently in all three files, for a fourth public name
     `TurmiteLean.Highways.PlateauSlideFailure.extra_public` (W9);
   - C6 a record added consistently for a name outside the namespace, `TurmiteLean.Parity.extra_outside` (W9);
   - C7 one table row's module changed to `TurmiteLean.Highways.PlateauTerminalSliding.Terminal` (W8);
   - C8 one table row's kind changed to `opaque` (W9);
   - C9 the table's row order swapped for two rows (W7);
   - C10 the signatures file with one block removed, and separately with a fourth block (W10; two invocations);
   - C11 `MODULE_SOURCE_DIR` pointing at a scratch directory that holds a third file `Extra.lean` beside copies of
     the two modules (W8, the converse);
   - C12 `scan` on the two genuine modules (as modules) and the two driver files (as drivers) passes;
   - C13 `scan` on four scratch copies of `MaskArcs.lean` (given as modules), each with one inserted line: a comment
     containing the bare word that rule 10 lists first, a tactic line `native_decide`, a line
     `set_option maxHeartbeats 400000 in`, a line `def extra : Nat := 0` — each must fail; and a fifth copy with a
     DOCSTRING line that begins with the word `instance` and nothing else changed — it must pass (the copies and the
     script that makes them are scratch files under `A/controls/`, never placed in the repository);
   - C14 the shell script run a second time with the SAME destination as a successful development run: exit 2,
     nothing changed in that destination (compare a listing with sizes and digests before and after), no Lean or
     Lake process started (the output shows none of the later steps' lines).
   A control that does not fail as required is a finding about the checker: fix the checker, log it, rerun ALL
   controls.
5. The repository build, once: `nice -n 19 lake build` (the default target), output to `A/lake_build.txt`, with the
   exit status and `date -u` appended; background option if it may exceed two minutes. Report the last line, the
   number of jobs, and every line that contains `warning` or `error` (expected: none).
6. State check, read-only: unfiltered status (expected 20 entries: the 19 and `?? scripts/plateau_slide_failure/`),
   `git -C ... diff --stat` empty, nothing staged, `shasum -a 256 -c` of `B/tracked.sha256` run with the repository
   as working directory (count the OK lines; every line OK), the two module digests again, and a listing of
   `scripts/plateau_slide_failure/` with lines, bytes, modes and sha256.

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). A module digest differs. The inventory shows a
record that W9 cannot classify (do not widen W9 yourself: report the record). A design decision of D4 cannot be met
as written (say which and why; propose). Anything would require changing an existing file.

## Hand-back 2 (your final message; concise, by item)
First line `PHASE 2 COMPLETE: focused driver written; controls run; nothing under docs; nothing staged` or
`STOPPED: ...`. Then: the four files (lines, bytes, sha256, mode); the development runs (how many, which passed,
times, the final run's complete stdout verbatim if it is short); the five outputs of the final development run
(bytes, sha256); the inventory of step 3 in full; the controls as a table (control, what was changed, exit status,
first diagnostic line, as required or not); checker faults found by the controls and their fixes; the repository
build; the state check; what the driver does NOT establish, in your own words; every departure from D4 and why;
every failure, rerun, breach and harness display with its clock reading — count your messages with more than one
tool call, your commands with a relative repository path and your commands with a second `cd` before you write a
number; whether your context was compacted; what you did NOT do.
