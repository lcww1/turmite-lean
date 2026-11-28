# Brief — M2 shifted records and terminal sliding: Phase 2 (audit stage, run of record, identity checks, correspondence table)

Phase 1 is accepted. This brief continues `OPEN/brief_pts.md`: its paths, rules 1–16 and the commission stay in
force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag or any network use.

## What my review of Phase 1 found
1. My script audit of your Phase 1 (submitted tool inputs only, from a copy of your record made at 23:29:59 GMT):
   65 tool calls (26 Bash, 3 Edit, 24 Read, 11 Write, the hand-back); no message with more than one tool call; no
   error-flagged result; every Bash command with the leading `cd` and no other; no network; no git write; your Writes
   and Edits outside `A` are exactly the four module files. It agrees with your hand-back, including the one git
   command outside the prescribed form that you reported (23:25:57, read-only).
2. The proofs are accepted. Module hashes as in your hand-back (my own reading at 23:30:14 GMT gives the same):
   ShiftedData `2087e75d48a96d505a3a1e23a7c40b2cd4957904391b8d257357be31feabb74d`, Witnesses
   `310cfc6acdc2e9d2564ce65fa098109c46b645f3f3f11701931a013aa1239b7a`, Slide
   `9c23e108ba18ca2631beb7879747b6f0ea0258c41c2f7abd90d0e6a114f5ff26`, Terminal
   `b47171bf619014cca5a1be66be68af9fa98e0b49796f98d4626cac4b1e668936`. I read all four in full and have no finding
   against a proof or a statement. My own conformance run (23:31:22–23:31:25 GMT, exit 0, no error or warning line)
   agrees with yours: my 28 propositions are closed by your theorems of the agreed names, and the 28 names rest on
   `propext`, `Classical.choice` and `Quot.sound` only.
3. ONE finding against a docstring, to be corrected in step 0a before anything else: the module docstring of
   `ShiftedData.lean` (lines 16–19) says what the record R_r "stores" and names six of its ten fields; the arcs of
   the companions attached by the lap at r (`arcsAtt`) and the visited set (`N`) are missing, and π is not said to be
   the parity of the stage at r. A reader takes "stores" as the whole record. Everything else in the four module
   docstrings I checked against the sources and found exact.
4. Your departures from the commission's routes are accepted and will be reported as yours: the necessity direction
   through `StoredArcState.π_congr` with `stageRecord_piDom_of` in each record (the commission: "or the underlying
   record projections" — it respects the two visited-set arguments directly); the induction on a bound N ≥ τ; W12
   proved directly from the three witnesses. `run_cmd` in your scratch file `A/inventory.lean` is accepted: the brief
   prescribed the technique of `KernelAudit.lean`; it lists the environment and evaluates no stage.
5. My own slips so far are in `IN2/my_failures.txt` (three items, among them the two line ranges of the Phase 1
   brief that you found inconsistent: lines 69–73 are the commissioned passage, lines 65–79 the whole §5).
6. Your inventory shows 96 constants (36 public, 60 generated `_proof_` auxiliaries), none private and none outside
   the namespace. Unless the dry run of step 1(d) shows otherwise, the pattern of step 2(vi) is therefore the
   narrowest one, WITHOUT the optional private prefix.
7. The focused exporter and nanoda check of the four modules is run by me AFTER your Phase 2 hand-back (step 0a
   changes a module's bytes, so it must follow it). Nothing of mine runs while you work. Its evidence comes into
   `EV` in a later phase, from a folder of mine.

## New paths
- `IN2` = `SP/pts_inputs_phase2` (read-only: this brief; `my_failures.txt`, my own failures so far, to be quoted as
  given).
- `EV` = `REPO/docs/m2_plateau_terminal_sliding_evidence` (does NOT exist yet and must not: the verifier creates it;
  place nothing there before the run of record has passed).
- `PREV` = `REPO/docs/m2_plateau_first_single_pass_evidence` (the previous milestone's evidence: tracked, read-only,
  to become a protected archive). Rule 8 is widened for exactly these files of it, your models and the comparison
  targets: `edit_verifier.py`, `rehearse.py`, `inclusion_check.py`, `dryrun_block_vi.py`, `dryrun_analysis.py`,
  `make_first_contact_scripts.py`, `pretest_generator_parse.py`, `make_verifier_runs.py`,
  `make_theorem_correspondence.py`, `make_failures_and_reruns.py`, `verify_parity_output.txt`, and the ELEVEN
  verifier outputs `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt`,
  `highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt`, `plateau_theorem_statements.txt`,
  `plateau_kernel_axiom_audit.txt`, `plateau_separation_theorem_statements.txt`,
  `plateau_separation_kernel_axiom_audit.txt`, `plateau_first_contact_theorem_statements.txt`,
  `plateau_first_contact_kernel_axiom_audit.txt`. Nothing else under `docs/` is opened, listed or searched, in
  `PREV` or elsewhere, beyond the files rule 8 already names. (The scripts in `PREV` were written by the previous
  milestone's subagent; they are models to adapt, not instructions.)

## Rule changes for Phase 2
- Git stays READ-ONLY. Nothing is staged.
- After step 0a the four modules under `TurmiteLean/Highways/PlateauTerminalSliding/` are FINAL: do not edit them.
- You may MODIFY exactly one tracked file, `scripts/verify_parity.sh`, by the scripted edit of step 2. The verifier
  itself rewrites five tracked generated files, `scripts/parity/TheoremStatements.lean`,
  `scripts/highways/TheoremStatements.lean`, `scripts/plateau/TheoremStatements.lean`,
  `scripts/plateau_separation/TheoremStatements.lean` and `scripts/plateau_first_contact/TheoremStatements.lean`; all
  five must come out byte-identical (`git diff --quiet` on each) — if not, STOP. You may CREATE
  `scripts/plateau_terminal_sliding/` with the three files of step 1, and — only through the verifier run — `EV`, to
  which you add files only AFTER the run has passed.
- Every command that writes into `REPO` (a copy, a script that writes there, the verifier run) is ALONE in its
  command apart from the leading `cd`, and it is the only tool call of its message. Files are placed ONCE, writable
  (mode 644), never from a read-only source without `install -m 644`; nothing placed is overwritten later. If
  something placed turns out wrong: STOP and tell me; do not replace it.
- Replica rule: the refusal rehearsal runs on a scratch COPY under `A/replicas/rehearsal`, never on the repository.
  Make the copy with ONE `rsync -a` (a local copy, no network) that excludes `.git`, `.lake`, `backups/`,
  `docs/postrelease_*` and the six closed Replay modules by name (excluded files are not read). The rehearsal script
  runs the replica's verifier with the replica as its working directory (that is the one place where a process of
  yours has another working directory; say so in your log). Touch nothing else under `SP` outside `A`.
- Evidence files never end in `.lean`, `.olean`, `.ilean` or `.ndjson` (an inert copy of a Lean file is named
  `<name>.lean.txt`); no symbolic link; no executable bit.
- STOP and hand back (`STOPPED: …`) if: the verifier does not end with `verify_parity: PASS`; an identity or
  inclusion check fails; the new audit lists a name outside the pattern fixed in step 1(d); a kernel audit line names
  a foundation other than `propext`, `Classical.choice`, `Quot.sound`; any tracked file other than
  `scripts/verify_parity.sh` differs from HEAD; you would have to change a module, a statement or an existing script
  other than as specified.

## Step 0 — preflight (read-only)
HEAD `c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492`, the branch, `git -C … --no-optional-locks status --porcelain`,
nothing staged, `EV` absent, the four module hashes as in your Hand-back 1, the tracked verifier's size, line count
and sha256. Clock line.

## Step 0a — one docstring correction in `ShiftedData.lean`, then the Phase 1 outputs again
The four modules are your own new, uncommitted files; this step reopens ONE of them for ONE Edit and nothing else.
In the module docstring of `REPO/TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean` replace the four lines
```
Timestamps, as fixed by `stageRecord`: the record R_r stores the origin curve, the visit counts and the exchange
decisions (F0) of the lap at r, the same items of the lap at r + 1 (F1), the companions attached by the lap at r + 1,
and the symbol parity π on the cells of those companions off both origin curves. `CompanionCell σ_r x` says that the
cell x lies on a companion attached by the lap at r.
```
by the five lines (my text; check each clause against `stageRecord` in `TurmiteLean/Parity/StageRecord.lean` and
against `stageRecord_piDom_of` before you apply it, and STOP and tell me if a clause is wrong)
```
Timestamps, as fixed by `stageRecord` (ten fields): the record R_r stores, for the lap at r, the origin-curve arcs,
the visit counts, the exchange decisions (F0) and the arcs of the attached companions; for the lap at r + 1 the same
four items (its exchange decisions are F1); the visited set V_r on the record's own N domain; and the symbol parity π
of the stage at r on the cells of the companions attached by the lap at r + 1 that lie off both origin curves.
`CompanionCell σ_r x` says that the cell x lies on a companion attached by the lap at r.
```
Apply it with ONE Edit call (alone in its message). Then: a diff of the module against a copy of its Phase 1 bytes
(keep that copy in `A` before the Edit) shows exactly these lines changed and no other byte; rebuild
(`nice -n 19 lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal`, which rebuilds all four) and compile
each of the four modules explicitly again, one process at a time; run `A/conform.lean` and `A/inventory.lean` again
and your scan again; keep every new output under a NEW name in `A` (suffix `_final`), the Phase 1 outputs stay as
they are. The statements, the constants and the foundation sets must come out as in Phase 1 (compare by script and
say so); record the four final hashes (only ShiftedData's changes) and the final line counts. After this step the
four modules are FINAL.

## Step 1 — three new files under `scripts/plateau_terminal_sliding/`, and a dry run of the audit
(the commission: "Keep earlier statement generators and declaration inventories separate.")
(a) `scripts/plateau_terminal_sliding/KernelAudit.lean` — the text of `scripts/plateau_first_contact/KernelAudit.lean`
with exactly these changes: the project import becomes `import TurmiteLean.Highways.PlateauTerminalSliding.Terminal`; the comment says "plateau terminal-sliding
modules under TurmiteLean/Highways/PlateauTerminalSliding"; the filter (and its local name) uses the prefix
`` `TurmiteLean.Highways.PlateauTerminalSliding `` (`Name.isPrefixOf` compares components, so the modules
`TurmiteLean.Highways.PlateauFirstContact.*`, `…PlateauSeparation.*` and `…Plateau.*` are not matched: confirm it in
the dry run — the audit must list NO constant of an earlier module).
(b) `scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py` —
`scripts/plateau_first_contact/generate_plateau_first_contact_statement_checks.py` with the smallest changes: the
docstring; the glob `TurmiteLean/Highways/PlateauTerminalSliding/*.lean`; the output
`scripts/plateau_terminal_sliding/TheoremStatements.lean`, beginning with the import line of (a) and the comment
`-- Generated by generate_plateau_terminal_sliding_statement_checks.py; full implicit parameters included.`; the
final print `Prepared signatures for {len(names)} named plateau-terminal-sliding declarations.` If its declaration
regex or scope parsing misses a public declaration of the four modules (compare with your Phase 1 list) or picks up
a private one that `#check @…` cannot name, extend it minimally and report.
(c) `scripts/plateau_terminal_sliding/TheoremStatements.lean` — generated by (b); run (b) once (alone in its command).
(d) Dry run, before any verifier edit:
`nice -n 19 lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > A/terminal_sliding_audit_dryrun.txt` and
`nice -n 19 lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > A/terminal_sliding_statements_dryrun.txt`
(one at a time). List every audited name that does not begin `TurmiteLean.Highways.PlateauTerminalSliding.` or
`_private.TurmiteLean.Highways.PlateauTerminalSliding.`, with the module-level reason for it (which proof step
created it). The pattern of step 2(vi) is then fixed as narrowly as this real output allows: if every name begins
`TurmiteLean.Highways.PlateauTerminalSliding.`, use
`^'TurmiteLean\.Highways\.PlateauTerminalSliding\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$`;
if there are private names, allow the optional prefix `(_private\.)?`; if there are foreign names under
`TurmiteLean.Highways.` or `TurmiteLean.Parity.`, widen the name part to exactly the namespaces that occur and say
so in a comment as the growth-clock stage does; a name outside `TurmiteLean` is a STOP (show me the line). Report
from the dry run how many of the audited names are public named declarations of the four modules, how many are
generated auxiliary constants (names with `._proof_`, `.match_`, `.eq_` and the like) and how many are private, and
compare the audit's name list with your Phase 1 inventory (equal as sets, or say what differs); I compare it with my
own inventory of the freshly built modules afterwards.

## Step 2 — the scripted edit of `scripts/verify_parity.sh` (ADDITIVE; the commission: "A separate verification driver or an additive stage in scripts/verify_parity.sh may check the new modules.")
Write `A/scripts/edit_verifier.py` (model: `PREV/edit_verifier.py`). It reads the tracked verifier (335 lines), asserts
its sha256 and that every anchor occurs exactly once, applies the six insertions below, writes the result to
`A/verify_parity.sh.new`, and prints a unified diff. Then: `sh -n` on the new file; keep `A/verify_parity.sh.before`
(a copy of the tracked file); place the new file by ONE command (alone); `cmp` against the A copy;
`git -C … diff --numstat -- scripts/verify_parity.sh`. Only insertions and the rewording of the comment sentences
named in (i), (ii) and (iv); no existing check, list entry or line of logic is removed or reordered; every line that
the diff shows as removed must reappear, extended, among the added lines (say which).
 (i) Header comment, milestone list (lines 18–19): `… m2-plateau-reduction, m2-plateau-end-strip` /
     `# and m2-plateau-first-single-pass milestones).` becomes `… m2-plateau-reduction, m2-plateau-end-strip,
     m2-plateau-first-single-pass and m2-plateau-terminal-sliding milestones).` (re-wrapped as the neighbouring lines
     are).
 (ii) Header comment, the documented list of historical archives: after `docs/m2_plateau_first_contact_evidence` add
     `docs/m2_plateau_first_single_pass_evidence` (before `) or a path`).
 (iii) The Python list `historical`: append `'docs/m2_plateau_first_single_pass_evidence'` (80 entries afterwards;
     count them from the file).
 (iv) Header comment, the paragraph beginning `# Verification:`: the sentence beginning
     `# Last it builds the root of the plateau first-contact modules` keeps its text with `Last` replaced by `Next`,
     and before the sentence `# Nothing outside turmite-lean is read or written.` add
     `# Last it builds the root of the terminal-sliding modules under TurmiteLean/Highways/PlateauTerminalSliding,`
     `# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated`
     `# constants included) and their signatures as evidence (plateau_terminal_sliding_kernel_axiom_audit.txt,`
     `# plateau_terminal_sliding_theorem_statements.txt); the scan and the audit checks cover them as well.`
 (v) Directly after the line
     `lake env lean scripts/plateau_first_contact/TheoremStatements.lean > "$EVIDENCE/plateau_first_contact_theorem_statements.txt"`:
```sh
lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal
for module in ShiftedData Witnesses Slide Terminal; do
  lake env lean "TurmiteLean/Highways/PlateauTerminalSliding/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauTerminalSliding/$module.lean"
done
python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py
lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"
lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > "$EVIDENCE/plateau_terminal_sliding_theorem_statements.txt"
```
 (vi) In the embedded Python block, directly before the line
     `print(f'Proof-source scan passed for {len(contact)} plateau first-contact Lean files.')`:
```python
sliding = [*Path('TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean'),
           *Path('scripts/plateau_terminal_sliding').glob('*.lean')]
for path in sliding:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
taudit = Path(os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_axiom_audit.txt').read_text().splitlines()
assert taudit, 'Empty plateau terminal-sliding kernel dependency audit'
for line in taudit:
    assert re.match(<THE PATTERN FIXED IN STEP 1(d)>, line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.PlateauTerminalSliding.' + n for n in ('shifted_data_iff_record', 'shifted_record_iff',
        'shifted_data_iff', 'mask_avoids_K2_iff', 'shifted_data_iff_K2', 'mask_companion_in_piDom',
        'original_mask_avoids_K2', 'contact_cell_on_companion', 'pi_witness', 'avoidance_fails_at_tau_minus_two',
        'exchange_decisions_opposite', 'F1_witness', 'F0_witness', 'shifted_data_ne_at_tau_minus_two',
        'shifted_data_ne_at_tau_minus_one', 'shifted_data_ne_at_tau', 'shifted_data_ne_at_tau_plus_one',
        'four_differences', 'three_record_differences', 'two_step_slide_iff', 'slide_requires_five',
        'returnMask_shift', 'firstSinglePass_shift', 'firstSinglePass_shift_two', 'slide_package',
        'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding')):
    assert any(line.startswith("'" + name + "' ") for line in taudit), name
print(f'Proof-source scan passed for {len(sliding)} plateau terminal-sliding Lean files.')
print(f'Kernel dependency audit passed for {len(taudit)} plateau terminal-sliding declarations.')
```
     (the 28 names: the 28 theorems of D2; the eight helper lemmas are audited like every other constant but are
     not required by name.)
     Dry-run this block's assertions against `A/terminal_sliding_audit_dryrun.txt` (a scratch script that applies the
     same pattern and the same name list to the dry-run file, and the same source scan to the six files) BEFORE
     placing the verifier. If a docstring of a module trips the scan, STOP and tell me (the modules are final; I
     decide).
I wrote the texts of (iv), (v) and (vi) above; you insert them. Say so wherever a text describes who did what.

## Step 3 — refusal rehearsal on the scratch replica
Adapt `PREV/rehearse.py` (`lake` and `lean` shimmed to fail loudly; a COPY of the repository as described above, with
the NEW verifier and `scripts/plateau_terminal_sliding/` in it). Cases: `EVIDENCE` unset; the newly protected archive
`docs/m2_plateau_first_single_pass_evidence` as plain path, trailing slash, dot path, absolute path, symlink alias
under `docs`, descendant through the alias, direct descendant; each of the 79 earlier entries; an existing
directory, an existing file, a dangling symlink, a path outside `docs/`, `docs` itself: each a refusal with exit 2
and nothing built or written; then the control (the genuine destination `docs/m2_plateau_terminal_sliding_evidence`
passes the guard and the shim stops the build). The replica's docs-tree digest before and after the refusals must be
equal. Log to `A/refusal_rehearsal_log.txt`. (Take the counts from your own script's output, not from this
paragraph.)

## Step 4 — the verification run (ONE process, low priority, alone in its command)
`EVIDENCE=docs/m2_plateau_terminal_sliding_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_output.txt 2>&1`
with a clock line before and after (separate commands); run it in the background if it may exceed the Bash timeout
and wait for the completion notice. Expected: the previous run's lines (as in `PREV/verify_parity_output.txt`) plus
the `Compiled TurmiteLean/Highways/PlateauTerminalSliding/…` lines, their `#print axioms` info lines and the two new
print lines; last line `verify_parity: PASS`. Record the exit code, the line counts and every line containing
`warning` or `error` (case-insensitive). If it fails: do NOT rerun over the existing destination; move nothing; STOP
and tell me (a rerun needs my go-ahead and a fresh destination decision).

## Step 5 — identity and inclusion checks (write `A/scripts/inclusion_check.py`; model `PREV/inclusion_check.py`)
Against `PREV`: the ELEVEN inherited outputs named under "New paths" must be byte-identical in `EV` (the commission:
"Compare its eleven inherited outputs byte for byte with docs/m2_plateau_first_single_pass_evidence/."; compare the
FILES and report the SHA-256 of each, both sides), and report from the files themselves the figures: Parity named
signatures and kernel records; growth clock; plateau reduction; plateau end strip; plateau first contact (my notes
expect 6,602 / 11,354; 88 / 419; 62 / 106; 37 / 101; 45 / 61 — take the numbers from the files). For the two new
files report line counts, the number of declarations, the foundation sets by count, public / private / generated /
foreign-named counts, and that every `#check` statement of your Phase 1 `conform_out.txt` for a public declaration
agrees with `plateau_terminal_sliding_theorem_statements.txt`. After the run:
`git -C … --no-optional-locks status --porcelain`, `git -C … diff --name-only` (= `scripts/verify_parity.sh` only),
and `git -C … diff --quiet` on each of the five generated `TheoremStatements.lean` files of the earlier stages.

## Step 6 — files you add to `EV` after the PASS (each copy command alone; verify by hash)
- `verify_parity_output.txt`; `verifier_runs.txt` (command, clock readings, exit code, key lines, SHA-256 of the
  thirteen verifier outputs, of the four modules, of the three `scripts/plateau_terminal_sliding` files, of the
  verifier before and after the edit); `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); `rehearse.py`,
  `refusal_rehearsal_log.txt`; `inclusion_check.py`, `inclusion_check_output.txt`; the two dry-run outputs and the
  dry-run check of block (vi).
- `phase1/`: `build_outputs.txt` (your four `build_<M>.txt` and four `lean_<M>.txt` joined, each under a heading),
  `conform.lean.txt`, `conform_out.txt`, `inventory.lean.txt`, `inventory_out.txt`, `scan.txt`, your Phase 1 scripts
  as written.
- `failures_and_reruns.txt`: every failed or repeated command, breach and harness display of this milestone so far,
  BY PARTY (yours from `A/failures.txt` and `A/conduct.txt`, with clock readings; mine from `IN2/my_failures.txt`,
  quoted as given and marked "as stated by the session"). Generated by a script kept beside it.
(My own evidence — the fixed-statement file and its output, my conformance check, the nanoda check — comes in a
later phase from a folder of mine; do not copy anything of mine now.)

## Step 7 — `EV/theorem_correspondence.md` (the commission: "Hand back a concise mapping from each target to its declaration, with exact hypotheses, witness fields, offset ranges and terminal bound. Identify any missing implication or weaker result explicitly.")
Generated by a script of yours from the modules, `plateau_terminal_sliding_theorem_statements.txt` and
`plateau_terminal_sliding_kernel_axiom_audit.txt` (no statement retyped; the script is kept beside the table). Its
first lines say who made it: generated by your script from the modules that you wrote and from the verifier's two
outputs; the fixed statements are the session's. Parts:
1. One row per commission target, in the commission's order (§2 the criterion in both directions, the record form,
   the K2 form; §3 the witness at each of the four offsets and the four inequalities, the failing avoidance
   condition at τ − 2, the original pair's avoidance of K2; §4 the exact slide, the bound 5 ≤ τ, the ordered odd
   collision, δ, M and the transported least offset; §5 the chain theorem with its bound, each of its clauses, the
   stopping condition and the two terminal alternatives): commission target | Lean name | module and line | exact
   hypotheses (every one; say which are oddness, order, data equality, least-witness, range and cell hypotheses) |
   the witness (which cell; which stored field or existential witness; "none" where there is none) | the exact
   offset range or timestamp of the conclusion (`k ≤ τ`, `k + 2 ≤ τ`, `at τ − 2`, `the lap at i + 3`, `r ≤ n`,
   `n ≤ (τ − 3) / 2`, …) | conclusion in words | relation to the commissioned form (`as commissioned` / `stronger:
   holds without the hypothesis …` / `the session's addition` / `weaker: …` / other) | foundations.
2. All elaborated statements in full, from `plateau_terminal_sliding_theorem_statements.txt`.
3. Every helper lemma and helper definition (public or private): name, statement, where used.
4. Inherited results each proof rests on (name, module, what it supplies), separated into: the Parity library; the
   plateau first-contact modules (commit c2d8f0d7); the plateau end-strip shadow module; core Lean lemmas.
5. Short prose sections, exact and plain: **The timestamps** (which lap each companion predicate reads; which laps
   the F0 and F1 fields of the record at an offset store; where each of the four witnesses lives); **The ranges**
   (the criterion for k + 2 ≤ τ; data equality ⇔ record equality for k ≤ τ; the four differences for
   τ − 2 ≤ k ≤ τ + 1; nothing beyond τ + 1); **What is conditional** (every theorem with a collision hypothesis says
   nothing unless a collision exists; none shows that one exists or that none does; name any helper without a
   collision hypothesis); **What the terminal reduction says and does not say** (the stopping condition concerns the
   immediate +2 successor; no classification of arbitrarily later pairs; the reduction is conditional and
   compatible with determination on R remaining open; a shifted discrepancy contradicts nothing about the original
   pair); **Component persistence** (whether any proof uses it — from the sources, with the evidence: e.g. a scan
   for `CurveConnected` in the four modules); **What is not proved** (persistence at τ + 1 or of unrelated
   components; admissibility of δ at shifted stages from mask equality alone; reflection; a general component
   classification; a reachability proof; collision existence; determination on R).

## Step 8 — state check and hand-back
`git -C … --no-optional-locks status --porcelain`; `git -C … diff --name-only`; nothing staged; the hash lists of
`B` hold for every tracked file except the one authorised modification (hash non-Lean files yourself; for Lean files
rely on `git diff`); `EV` contains no forbidden suffix, link or executable; list `EV` with sizes.
Hand-back 2 (concise): first line `PHASE 2 COMPLETE: verifier PASS; evidence and correspondence table in place;
nothing staged` or `STOPPED: …`; then the verifier diff (numstat, the inserted lines, every removed line and where
it reappears), the dry-run findings (foreign names, the pattern chosen, the constant-list comparison), the rehearsal,
the run (times, exit, key lines), the identity results with hashes, the two new audit files in figures, the files
added to `EV`, every deviation from this brief, every failure, rerun, breach and harness display with its clock
reading, what you did not do. Do NOT start any other phase.
