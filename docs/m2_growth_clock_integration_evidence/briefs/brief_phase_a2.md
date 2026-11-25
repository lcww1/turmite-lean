# Brief — M2 growth-clock integration: Phase A2 (verifier, verification run, manifest and tables)

Phase A is accepted. This brief continues `OPEN/brief_gci.md`: its paths, its rules 1–15 and the commission stay in
force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag or any network use.

## New paths
- `IN2` = `SP/gci_inputs_a2` (read-only: this brief, `provenance_facts_v2.md` — it REPLACES `OPEN/provenance_facts.md`).
- `OE` = `SP/gci_orch_evidence` (read-only: files that I, the orchestrating session, made and that you copy into the
  evidence directory byte for byte: `provenance/`, `orchestrator_checks/`, `term_correspondence/`; list with hashes
  in `IN2/STAGED_SHA256SUMS`).
- `EV` = `REPO/docs/m2_growth_clock_integration_evidence` (does NOT exist yet and must not: the verifier creates it).

## What my review of Phase A found (act on the first two)
1. One of your messages carried THREE tool calls (three Reads of your input files, issued 22:22:52–22:22:54):
   rule 2 allows one. Your hand-back did not report it. Log it now in `A/conduct.txt` as breach B2 and keep to one
   tool call per message from here on — Reads included.
2. The `cp` loop that placed the whole files (22:39:40) shared its command with a clock line and a test. From now on
   every command that writes into `REPO` (a copy, a script that writes there, the verifier run) is ALONE in its
   command apart from the leading `cd`.
3. Accepted: no Footprint module; two roots (`EdgeClock`, `VisitedBridge`); `Clock` importing `TourStarts`. The nine
   modules are FINAL: do not edit them. The phrase "the integration manifest" in the reduced modules' headers will be
   made true by the file `EV/INTEGRATION_MANIFEST.md` (step 7).
4. My own checks (source comparison, name-resolution and command context, import closure, statement conformance)
   agree with yours. Beyond them I compared the M5-compiled and the M2-compiled modules constant by constant
   (`IN2/provenance_facts_v2.md`, last sections): every public statement is the same kernel term in both builds.

## Rule changes for Phase A2
- Rule 4 (git) stays READ-ONLY. Nothing is staged.
- Rule 11 becomes: you may MODIFY exactly one tracked file, `scripts/verify_parity.sh`, by the scripted edit of
  step 2. The verifier itself rewrites the tracked `scripts/parity/TheoremStatements.lean`; it must come out
  byte-identical (`git diff --quiet` on it) — if not, STOP. You may CREATE: `scripts/highways/` with the three files
  of step 1, and — only through the verifier run — `EV`, to which you add files only AFTER the run has passed.
- Replica rule: the refusal rehearsal runs on a scratch COPY under `A/replicas/rehearsal`, never on the repository.
  Make the copy with ONE `rsync -a` that excludes `.git`, `.lake`, `backups/`, `docs/postrelease_*` and the six
  closed Replay modules by name (excluded files are not read). Touch nothing else under `SP` outside `A`: older
  scratch replicas of earlier milestones exist there and must be left alone.
- Evidence files never end in `.lean`, `.olean`, `.ilean` or `.ndjson` (an inert copy of a Lean file is named
  `<name>.lean.txt`); no symbolic link; no executable bit.
- STOP and hand back (`PHASE A2 STOPPED: …`) if: the verifier does not end with `verify_parity: PASS`; an inclusion
  check fails; the highways audit lists a name outside the pattern of step 2(vi); a kernel audit line names an axiom
  other than `propext`, `Classical.choice`, `Quot.sound`; any tracked file other than `scripts/verify_parity.sh`
  differs from HEAD; you would have to change a module, a statement or an existing script other than as specified.

## Step 0 — preflight (read-only)
HEAD `97a2556980d81e74b0f796405c7155e2a845de56`, the branch, `git --no-optional-locks status --porcelain` (19
entries: the author's 17, the verbatim record, `TurmiteLean/Highways/`), nothing staged, `EV` absent, the nine
module hashes as in your hand-back. Clock line.

## Step 1 — three new files under `scripts/highways/`
(a) `scripts/highways/KernelAudit.lean` — exactly this text (if the pinned Lean rejects an API detail, make the
smallest change that compiles and report it):
```lean
import TurmiteLean.Highways.EdgeClock
import TurmiteLean.Highways.VisitedBridge
import Lean

-- Kernel dependency audit of every constant whose defining module is one of the growth-clock modules under
-- TurmiteLean/Highways, private and generated auxiliary constants included. Any axiom-level (unproved)
-- declaration in those modules aborts the audit.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let inHighways (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (`TurmiteLean.Highways).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let names := env.constants.toList.map Prod.fst |>.filter inHighways
  let names := names.toArray.qsort (fun a b => a.toString < b.toString)
  for name in names do
    if let some (.axiomInfo _) := env.find? name then
      throwError "Unproved project declaration: {name}"
    let used ← collectAxioms name
    if used.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      let dependencies := String.intercalate ", " (used.qsort Name.lt |>.map Name.toString |>.toList)
      logInfo m!"'{name}' depends on axioms: [{dependencies}]"
```
(b) `scripts/highways/generate_highways_statement_checks.py` — the parity generator
(`scripts/parity/generate_parity_statement_checks.py`, read it) adapted with the smallest changes: the docstring;
the glob `TurmiteLean/Highways/*.lean` (no `All.lean` exclusion); the output
`scripts/highways/TheoremStatements.lean`, beginning with the two import lines of the roots and the comment
`-- Generated by generate_highways_statement_checks.py; full implicit parameters included.`; the final print
`Prepared signatures for {len(names)} named growth-clock declarations.` Like the parity generator it lists public
named declarations only (private ones are covered by the kernel audit). If its scope parsing meets a construct of
the nine modules that it cannot handle, extend it minimally and report.
(c) `scripts/highways/TheoremStatements.lean` — generated by (b); run (b) once now (alone in its command) and
compile nothing yet.

## Step 2 — the scripted edit of `scripts/verify_parity.sh`
Write `A/scripts/edit_verifier.py` (model: `docs/m6_stage13_reachability_exclusion_evidence/edit_verifier.py`, a
tracked file you may read). It reads the tracked verifier, asserts that every anchor occurs exactly once, applies the
six insertions below, writes the result to `A/verify_parity.sh.new`, and prints a unified diff. Then: `sh -n` on the
new file; keep `A/verify_parity.sh.before` (a copy of the tracked file); place the new file by ONE `cp` (alone);
`cmp` against the A copy; `git diff --numstat -- scripts/verify_parity.sh`. Only insertions and the rewording of the
two comment sentences named in (i) and (iv); no existing check, list entry or line of logic is removed or reordered.
 (i) Header comment, milestone list: `… m6-stage13-zero-forcing and m6-stage13-reachability-exclusion milestones).`
     becomes `… m6-stage13-zero-forcing, m6-stage13-reachability-exclusion and m2-growth-clock-integration
     milestones).` (re-wrapped as the neighbouring lines are).
 (ii) Header comment, the documented list of historical archives: after `docs/m6_stage13_zero_forcing_evidence` add
     `docs/m6_stage13_reachability_exclusion_evidence` and `docs/m6_nanoda_audit_record_evidence`.
 (iii) The Python list `historical`: append `'docs/m6_stage13_reachability_exclusion_evidence'` and
     `'docs/m6_nanoda_audit_record_evidence'` (74 entries afterwards).
 (iv) Header comment, the paragraph beginning `# Verification:`: add the sentence
     `# It then builds the two roots of the growth-clock modules under TurmiteLean/Highways, compiles each of them,`
     `# and writes their kernel dependency audit (by defining module, private constants included) and their`
     `# signatures as evidence (highways_kernel_axiom_audit.txt, highways_theorem_statements.txt).`
     before the sentence `Nothing outside turmite-lean is read or written.`
 (v) Directly after the line `lake env lean scripts/parity/TheoremStatements.lean > "$EVIDENCE/theorem_statements.txt"`:
```sh
lake build TurmiteLean.Highways.EdgeClock TurmiteLean.Highways.VisitedBridge
for module in WordWalker FourLeftFourRight GrowthClock AreaClock ZeroTours TourStarts Clock EdgeClock VisitedBridge; do
  lake env lean "TurmiteLean/Highways/$module.lean"
  echo "Compiled TurmiteLean/Highways/$module.lean"
done
python3 scripts/highways/generate_highways_statement_checks.py
lake env lean scripts/highways/KernelAudit.lean > "$EVIDENCE/highways_kernel_axiom_audit.txt"
lake env lean scripts/highways/TheoremStatements.lean > "$EVIDENCE/highways_theorem_statements.txt"
```
 (vi) In the embedded Python block, directly before the line `print(f'Proof-source scan passed for {len(sources)} Lean files.')`:
```python
highways = [*Path('TurmiteLean/Highways').glob('*.lean'), *Path('scripts/highways').glob('*.lean')]
for path in highways:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
haudit = Path(os.environ['EVIDENCE'] + '/highways_kernel_axiom_audit.txt').read_text().splitlines()
assert haudit, 'Empty growth-clock kernel dependency audit'
for line in haudit:
    assert re.match(r"^'(_private\.)?TurmiteLean\.Highways\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in ('TurmiteLean.Highways.ofParity_step', 'TurmiteLean.Highways.GrowthClock.fast_parity',
             'TurmiteLean.Highways.GrowthClock.footprint_at_offset', 'TurmiteLean.Highways.EdgeClock.return_balance',
             'TurmiteLean.Highways.EdgeClock.local_hit_clock', 'TurmiteLean.Highways.EdgeClock.sharp_zero_clock',
             'TurmiteLean.Highways.EdgeClock.sharp_zero_area', 'TurmiteLean.Highways.EdgeClock.sharp_quarter_area',
             'TurmiteLean.Highways.VisitedBridge.seen_at_return'):
    assert any(line.startswith("'" + name + "' ") for line in haudit), name
print(f'Proof-source scan passed for {len(highways)} growth-clock Lean files.')
print(f'Kernel dependency audit passed for {len(haudit)} growth-clock declarations.')
```
     (`import os` already precedes that point in the block; check it. If the audit prints a private name in another
     form than `_private.TurmiteLean.Highways.…`, or any name outside the pattern, STOP and show me the line.)

## Step 3 — refusal rehearsal on the scratch replica
Adapt `docs/m6_stage13_reachability_exclusion_evidence/rehearse.py` (read it; `lake` and `lean` shimmed to fail
loudly; a COPY of the repository as described above, with the NEW verifier and `scripts/highways/` in it). Cases:
`EVIDENCE` unset (1); each of the two newly protected archives as plain path, trailing slash, dot path, absolute
path, symlink alias under `docs`, descendant through the alias, direct descendant (14); each of the 72 earlier
entries (72); an existing directory, an existing file, a dangling symlink, a path outside `docs/`, `docs` itself (5):
92 refusals, each exit 2 with nothing built or written; then the control (the genuine destination
`docs/m2_growth_clock_integration_evidence` passes the guard and the shim stops the build): 93 in all. The replica's
docs-tree digest before and after the refusals must be equal. Log to `A/refusal_rehearsal_log.txt`.

## Step 4 — the verification run (ONE process, low priority, alone in its command)
`EVIDENCE=docs/m2_growth_clock_integration_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_output.txt 2>&1`
with a clock line before and after (separate commands); run it in the background if it may exceed the Bash timeout
and wait for the completion notice. Expected (the last run, three days ago: 235 `Compiled TurmiteLean/Parity/…`
lines, `Proof-source scan passed for 237 Lean files.`, 6602 signatures, 11354 kernel records, `Preserved all 548
baseline named signatures and 1198 kernel dependency records.`, about three minutes) plus the nine Highways compile
lines, their `#print axioms` info lines, and the two new print lines; last line `verify_parity: PASS`. Record the
exit code, the line counts and every line containing `warning` or `error` (case-insensitive). If it fails: do NOT
rerun over the existing destination; move nothing; STOP and report (a rerun needs my go-ahead, and the first
destination would have to be moved out whole, never deleted).

## Step 5 — inclusion and identity checks (the established checks; write `A/scripts/inclusion_check.py`)
Against `docs/m6_stage13_reachability_exclusion_evidence/`: `theorem_statements.txt`, `kernel_axiom_audit.txt` and
`toolchain.txt` of `EV` must be byte-identical to the previous ones (the Parity library is unchanged; report SHA-256
of each), and — the inclusion form, model `docs/m6_stage13_reachability_exclusion_evidence/inclusion_check.py` —
every previous signature block and every previous kernel record must be present unchanged. For the two new files
report line counts, the number of declarations, the axiom sets by count, and that every line of your Phase A
`targets_out.txt` statement for a public declaration agrees with `highways_theorem_statements.txt` (same elaborated
statements). After the run: `git --no-optional-locks status --porcelain` (expected: the author's 17, the verbatim
record, `TurmiteLean/Highways/`, `scripts/highways/`, `docs/m2_growth_clock_integration_evidence/`, and
` M scripts/verify_parity.sh`), `git diff --name-only` = `scripts/verify_parity.sh` only.

## Step 6 — files you add to `EV` after the PASS (each copy command alone; verify by hash)
- `verify_parity_output.txt`; `verifier_runs.txt` (command, clock readings, exit code, key lines, SHA-256 of the five
  verifier outputs, of the nine modules, of the three `scripts/highways` files, of the verifier before and after the
  edit); `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); `rehearse.py`, `refusal_rehearsal_log.txt`;
  `inclusion_check.py`, `inclusion_check_output.txt`.
- `phase_a/`: `verbatim_check.txt`, `targets.lean.txt` (inert copy of your `targets.lean`), `targets_out.txt`,
  `collision_check.txt`, `kept_decide_rfl.txt`, `deps_closure.txt`, `per_target.tsv`, `build_outputs.txt` (your nine
  `build_<M>.txt` joined, each under a heading), and your Phase A scripts (`*.py`, as written).
- `provenance/`, `orchestrator_checks/`, `term_correspondence/`: copies of `OE/…`, byte for byte (compare with
  `IN2/STAGED_SHA256SUMS`). They are mine; the manifest says so.
- `declaration_map.tsv` (your `A/decl_map.tsv`; if you regenerate it, say what changed).
- `failures_and_reruns.txt`: every failed or repeated command, breach and harness display of this milestone, BY
  PARTY (yours from `A/failures.txt` and `A/conduct.txt`, with clock readings; mine from the list at the end of this
  brief, quoted as given).

## Step 7 — `EV/INTEGRATION_MANIFEST.md` (the source/dependency/provenance manifest)
Concise, factual, every figure from a file or an output you saw; facts about the M5 are "established by the
orchestrating session" (`IN2/provenance_facts_v2.md`) and cite its files under `provenance/`. Sections:
1. What was integrated, in three sentences; the open premise of `sharp_quarter_area` named as open.
2. The M5 side: host, atlas repository and HEAD, base commit, research packages; the library base (`3faac026`).
3. Sources used: the 14 modules of the chain (M5 path, bytes, SHA-256) and what became of each (whole / whole
   except the import line / reduced / not integrated, with the reason in a few words).
4. Destination modules: path, lines, bytes, SHA-256, source, import line then and now, namespace.
5. Dependency closure: the 60 modules; for the 51 library modules a table file `closure_library_hashes.tsv` (module,
   M2 SHA-256, the M5 snapshot's SHA-256 from `S/inventory/research_lean_before.sha256` under
   `LLRR-area-doubling-20261120/lean/`, equal or not) — hash named files only, names from
   `OE/orchestrator_checks/new_closure_modules.txt`; and which of the eight foundational modules that the commission
   names are in the closure.
6. Kept and omitted declarations: counts per module; the full list is `declaration_map.tsv`; closed-instance
   evaluations: none kept (cite `phase_a/kept_decide_rfl.txt`), where the omitted ones are.
7. Same theorem? — the three layers of evidence, each named for what it is: identical source text (yours and my
   comparison); unchanged elaboration context (name resolution, commands, dropped imports); identical kernel terms
   in the two builds (`term_correspondence/`), with its stated limits.
8. Collection record: counts of fetched files, the stationarity checks, what was not fetched.
9. Not covered by this manifest.

## Step 8 — `EV/theorem_correspondence.md` (the theorem correspondence table)
Generated by a script of yours from `declaration_map.tsv`, `targets_out.txt` and the module files (no statement
retyped). For every PUBLIC declaration of the nine modules one row: commission item (§3 A, B, C, or "support"),
full name, kind, M5 source file and line, destination module and line, axioms, text status (`whole file` / `kept
verbatim` / `new`), term status from `term_correspondence/olean_compare_out.txt` (`identical term` /
`identical up to hygienic binder names` / `no M5 counterpart`). Below the table, the elaborated statements in full
for the results that the commission names: `ofParity_step`, `fast_parity`, `footprint_at_offset`,
`footprint_sandwich`, `first_clock`, `first_clock_error`, `confined_prefix`, `area_at_offset`, `hit4_first`,
`physical_clock`, `transfer_epoch`, `zero_gap_flat`, `gap_price`, `zero_le_elapsed`, `interval_price`,
`quadratic_productive_budget`, `transfer_quadratic`, `discovery_tour_even`, `physical_offset`,
`discoveries_plus_zero`, `edge_step`, `return_balance`, `bits_bound`, `odd_rank_interval`, `odd_paid`,
`even_partial`, `local_hit_clock`, `sharp_zero_clock`, `sharp_zero_area`, `sharp_quarter_area`, and the four
`VisitedBridge` theorems; and the definitions as `#print` shows them (take them from
`orchestrator_checks/conform_out.txt`): `Word`, `State`, `step`, `orbit`, `blank`, `llrr`, `ofParity`, `T`,
`field`, `L`, `Seen`, `FirstAt`, `sites`, `area`, `hit`, `H4`, `H8`, `tour`, `start`, `finish`, `zeroGap`,
`zeroWork`, `R`, `Z`, `oddTime`, `edgeBit`, `cellBits`, `bits`. Then three short prose sections, exact and plain:
 - **Conventions preserved** (commission §3 A): one line each for turn–increment–move (`step`), blank start, origin
   and north heading (`blank`), physical step time (`orbit`), return and lap indexing (`T`, `field`, `L`), the symbol
   and heading conventions (`ofParity`, `ofParity_step`, `llrr`), each tied to the definition it rests on. Say that
   no second LLRR semantics was created: the word walker is the M5's, and `ofParity_step` / `fast_parity` are the
   proved correspondence to the parity walker.
 - **The inclusive visited-set convention** (commission §3 B): `Seen` is inclusive (`u ≤ t`); the walker's `visited`
   flag at time `t` is the strict footprint (`u < t`); [V1]–[V4] with the endpoint case (a return `T i`, `0 < i`:
   equal to the stored `visitedIter i`) and the initial case (`i = 0`: they differ exactly at the origin — say only
   what [V4] proves). Do not identify differently timed notions anywhere.
 - **Differences from the M5 sources** — every one: import lines, the three reduced modules, private-name module
   prefixes, hygienic binder names, the dropped `open DebtGrowth …` line; and "no statement differs".

## Step 9 — state check and hand-back
`git --no-optional-locks status --porcelain`; `git diff --name-only`; nothing staged; the hash lists of `B` hold for
every tracked file except `scripts/verify_parity.sh` (hash non-Lean files yourself; for Lean files rely on
`git diff`); `EV` contains no forbidden suffix, link or executable; list `EV` with sizes.
Hand-back (concise): first line `PHASE A2 COMPLETE: verifier PASS; evidence, manifest and tables in place; nothing
staged` or `PHASE A2 STOPPED: …`; then the verifier diff (numstat and the inserted lines), the run (times, exit, key
lines), the inclusion results with hashes, the two new audit files in figures, the files added to `EV`, every
deviation from this brief, every failure, rerun, breach and harness display with its clock reading, what you did not
do. Do NOT start Phase D (the paper audit) or any other phase.

## My own failures and odd commands so far (for `failures_and_reruns.txt`, quoted as given)
- 22:06:08 GMT: my first `ssh` call failed ("No route to host"; the address was not yet resolved on the local
  network); after one `ping` the same command worked.
- 22:09:08: one remote git inspection failed because I held the git command in a shell variable, which the M5's zsh
  does not split into words; repeated at 22:09:19 with a shell function.
- One local command ended with exit code 1 because its last step was a `cmp` of two unlike files of equal size.
- 22:25:13: a script of mine stopped on a `KeyError` (the dyadic packages' pinned-input files have two layouts), so
  the fetch that followed in the same command ran `tar` over SSH with an EMPTY file list (nothing was transferred)
  and its check stopped on an empty line; redone at 22:25:41 with a reader that accepts both layouts.
- One listing command ended with exit code 1 because the last test of its shell loop was false.
- After my term comparison (which ended 23:11:30): the first run of my `olean_alpha_detail.lean` failed three
  times in one command on a field name that the pinned Lean does not have (`mainModule`; it is `ctx`); corrected
  and rerun.
- 23:21: I called my own self-audit script without its arguments (a Python `IndexError`); repeated correctly.
- The three results of mine that the harness flagged as errors since the commission are the `cmp` case (22:10:54),
  the listing loop (22:23:54) and the `KeyError` case (22:25:13); the other items above failed inside a command
  that went on.
- Clock-log slips of mine, corrected in later entries: a heading range "22:04 to 22:14" on an entry stamped
  22:13:54; "99 lines by my count pending" for a file of 95 lines; a hash left out of one entry.
- A sealed note of mine on the paper audit contained a wrong statement about the LLRR rotor (corrected in a later
  sealed file before any use).
