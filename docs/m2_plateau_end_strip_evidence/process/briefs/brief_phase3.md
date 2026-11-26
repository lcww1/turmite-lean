# Brief — M2 plateau end strip: Phase 3 (verifier stage, run of record, identity checks, correspondence table)

Phase 2 is accepted. This brief continues `OPEN/brief_pes.md` and the Phase 2 go-ahead: their paths, rules 1–16 and
the commission stay in force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag or
any network use.

## What my review of Phase 2 found
1. My script audit of your Phase 2 (both segments, submitted tool inputs only): 12 + 45 tool calls; no message with
   two calls; every Bash command with the leading `cd` and no other; no network; no git write; your Writes outside
   `A` are exactly the three module files; one error-flagged result (21:54:19 UTC, your F1, a scratch command).
   It agrees with your hand-back, the double `lean --version` included.
2. The append is accepted. My check: 49,855 bytes; the first 34,059 bytes keep sha256 `8c759a39…9906`; 22 lines
   added, none removed; the last 15,796 bytes are the pinned fourth version (`5c1d6049…ef13`).
3. The modules are accepted and FINAL (Shadow `55333f5d…048b`, EndStrip `c31a0151…28a0`, Infinitude `2d38be29…a6eb`,
   the hashes of your hand-back). I read all three in full. My own conformance run agrees with yours: my 32
   propositions are closed by your theorems of the agreed names, the two definitions equal my text by `rfl`, and the
   34 names rest on `propext`, `Classical.choice` and `Quot.sound` only. `third_last_odd_return_mem` keeps my fixed
   hypothesis `0 < m` under the binder `_pos`: it stays as fixed; the correspondence table says that the hypothesis
   is not used by the proof (my statement carried one hypothesis too many; I record it as mine).
4. A focused nanoda audit of the three modules was run by me BEFORE this brief was sent (one heavy process at a
   time: nothing of mine runs while you work). Its evidence comes into `EV` in a later phase, from a folder of mine.

## New paths
- `IN3` = `SP/pes_inputs_phase3` (read-only: this brief; `my_failures.txt`, my own failures so far, to be quoted as
  given).
- `EV` = `REPO/docs/m2_plateau_end_strip_evidence` (does NOT exist yet and must not: the verifier creates it).
- `PREV` = `REPO/docs/m2_plateau_reduction_evidence` (the previous Lean milestone's evidence: tracked, read-only, to
  become a protected archive; its `edit_verifier.py`, `rehearse.py`, `inclusion_check.py`, `dryrun_block_vi.py`,
  `make_verifier_runs.py` and `make_theorem_correspondence.py` are your models).

## Rule changes for Phase 3
- Git stays READ-ONLY. Nothing is staged.
- The three modules under `TurmiteLean/Highways/PlateauSeparation/` are FINAL: do not edit them.
- You may MODIFY exactly one further tracked file, `scripts/verify_parity.sh`, by the scripted edit of step 2. The
  verifier itself rewrites three tracked generated files, `scripts/parity/TheoremStatements.lean`,
  `scripts/highways/TheoremStatements.lean` and `scripts/plateau/TheoremStatements.lean`; all three must come out
  byte-identical (`git diff --quiet` on each) — if not, STOP. You may CREATE `scripts/plateau_separation/` with the
  three files of step 1, and — only through the verifier run — `EV`, to which you add files only AFTER the run has
  passed.
- Every command that writes into `REPO` (a copy, a script that writes there, the verifier run) is ALONE in its
  command apart from the leading `cd`. Files are placed ONCE, writable (mode 644), never from a read-only source
  without `install -m 644`; nothing placed is overwritten later. If something placed turns out wrong: STOP and tell
  me; do not replace it.
- Replica rule: the refusal rehearsal runs on a scratch COPY under `A/replicas/rehearsal`, never on the repository.
  Make the copy with ONE `rsync -a` that excludes `.git`, `.lake`, `backups/`, `docs/postrelease_*` and the six
  closed Replay modules by name (excluded files are not read). Touch nothing else under `SP` outside `A`: scratch
  replicas of earlier milestones exist there and must be left alone.
- Evidence files never end in `.lean`, `.olean`, `.ilean` or `.ndjson` (an inert copy of a Lean file is named
  `<name>.lean.txt`); no symbolic link; no executable bit.
- STOP and hand back (`STOPPED: …`) if: the verifier does not end with `verify_parity: PASS`; an identity or
  inclusion check fails; the new audit lists a name outside the pattern fixed in step 1(d); a kernel audit line names
  a foundation other than `propext`, `Classical.choice`, `Quot.sound`; any tracked file other than
  `scripts/verify_parity.sh` and `docs/m2_plateau_separation_audit_report.md` differs from HEAD; you would have to
  change a module, a statement or an existing script other than as specified.

## Step 0 — preflight (read-only)
HEAD `fa03343ad3e7857ca905dfbb0b0a23345d064240`, the branch, `git --no-optional-locks status --porcelain`, nothing
staged, `EV` absent, the three module hashes as in your Hand-back 2, the appended report's size and sha256 as in your
Hand-back 2. Clock line.

## Step 1 — three new files under `scripts/plateau_separation/`, and a dry run of the audit
(a) `scripts/plateau_separation/KernelAudit.lean` — the text of `scripts/plateau/KernelAudit.lean` with exactly these
changes: the two project imports become the ONE line `import TurmiteLean.Highways.PlateauSeparation.Infinitude`; the
comment says "plateau end-strip modules under TurmiteLean/Highways/PlateauSeparation"; the filter (and its local
name) uses the prefix `` `TurmiteLean.Highways.PlateauSeparation `` (`Name.isPrefixOf` compares components, so the
modules `TurmiteLean.Highways.Plateau.*` are not matched: confirm it in the dry run).
(b) `scripts/plateau_separation/generate_plateau_separation_statement_checks.py` —
`scripts/plateau/generate_plateau_statement_checks.py` with the smallest changes: the docstring; the glob
`TurmiteLean/Highways/PlateauSeparation/*.lean`; the output `scripts/plateau_separation/TheoremStatements.lean`,
beginning with the import line of (a) and the comment
`-- Generated by generate_plateau_separation_statement_checks.py; full implicit parameters included.`; the final
print `Prepared signatures for {len(names)} named plateau-separation declarations.` If its declaration regex or
scope parsing misses a public declaration of the three modules (compare with your Phase 2 list), extend it minimally
and report.
(c) `scripts/plateau_separation/TheoremStatements.lean` — generated by (b); run (b) once (alone in its command).
(d) Dry run, before any verifier edit:
`nice -n 19 lake env lean scripts/plateau_separation/KernelAudit.lean > A/separation_audit_dryrun.txt` and
`nice -n 19 lake env lean scripts/plateau_separation/TheoremStatements.lean > A/separation_statements_dryrun.txt`
(one at a time). List every audited name that does not begin `TurmiteLean.Highways.PlateauSeparation.` or
`_private.TurmiteLean.Highways.PlateauSeparation.`, with the module-level reason for it (which proof step created
it). The pattern of step 2(vi) is then fixed as narrowly as this real output allows: if there is no foreign name, use
`^'(_private\.)?TurmiteLean\.Highways\.PlateauSeparation\.[^ ]+' (…)$`; if there are foreign names under
`TurmiteLean.Highways.` or `TurmiteLean.Parity.`, widen to `TurmiteLean\.(Highways|Parity)\.` and say so in a comment
exactly as the growth-clock stage does; a name outside `TurmiteLean` is a STOP (show me the line). Report from the dry run how many of the audited names are
public named declarations of the three modules, how many are generated auxiliary constants (names with `._proof_`,
`.match_` and the like) and how many are private; I compare the audit's name list with my own inventory of the
freshly built modules afterwards.

## Step 2 — the scripted edit of `scripts/verify_parity.sh` (ADDITIVE)
Write `A/scripts/edit_verifier.py` (model: `PREV/edit_verifier.py`). It reads the tracked verifier (249 lines),
asserts that every anchor occurs exactly once, applies the six insertions below, writes the result to
`A/verify_parity.sh.new`, and prints a unified diff. Then: `sh -n` on the new file; keep
`A/verify_parity.sh.before` (a copy of the tracked file); place the new file by ONE command (alone); `cmp` against
the A copy; `git diff --numstat -- scripts/verify_parity.sh`. Only insertions and the rewording of the comment
sentences named in (i), (ii) and (iv); no existing check, list entry or line of logic is removed or reordered; every
line that the diff shows as removed must reappear, extended, among the added lines (say which).
 (i) Header comment, milestone list: `… m6-stage13-reachability-exclusion, m2-growth-clock-integration and
     m2-plateau-reduction milestones).` becomes `… m6-stage13-reachability-exclusion, m2-growth-clock-integration,
     m2-plateau-reduction and m2-plateau-end-strip milestones).` (re-wrapped as the neighbouring lines are).
 (ii) Header comment, the documented list of historical archives: after `docs/m2_growth_clock_integration_evidence`
     add `docs/m2_plateau_reduction_evidence` and `docs/m2_plateau_separation_audit_evidence`.
 (iii) The Python list `historical`: append `'docs/m2_plateau_reduction_evidence'` and
     `'docs/m2_plateau_separation_audit_evidence'` (77 entries afterwards; count them from the file).
 (iv) Header comment, the paragraph beginning `# Verification:`: before the sentence
     `# Nothing outside turmite-lean is read or written.` add
     `# Last it builds the root of the plateau end-strip modules under TurmiteLean/Highways/PlateauSeparation,`
     `# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated`
     `# constants included) and their signatures as evidence (plateau_separation_kernel_axiom_audit.txt,`
     `# plateau_separation_theorem_statements.txt); the scan and the audit checks cover them as well.`
 (v) Directly after the line
     `lake env lean scripts/plateau/TheoremStatements.lean > "$EVIDENCE/plateau_theorem_statements.txt"`:
```sh
lake build TurmiteLean.Highways.PlateauSeparation.Infinitude
for module in Shadow EndStrip Infinitude; do
  lake env lean "TurmiteLean/Highways/PlateauSeparation/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauSeparation/$module.lean"
done
python3 scripts/plateau_separation/generate_plateau_separation_statement_checks.py
lake env lean scripts/plateau_separation/KernelAudit.lean > "$EVIDENCE/plateau_separation_kernel_axiom_audit.txt"
lake env lean scripts/plateau_separation/TheoremStatements.lean > "$EVIDENCE/plateau_separation_theorem_statements.txt"
```
 (vi) In the embedded Python block, directly before the line
     `print(f'Proof-source scan passed for {len(plateau)} plateau-reduction Lean files.')`:
```python
separation = [*Path('TurmiteLean/Highways/PlateauSeparation').glob('*.lean'),
              *Path('scripts/plateau_separation').glob('*.lean')]
for path in separation:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
saudit = Path(os.environ['EVIDENCE'] + '/plateau_separation_kernel_axiom_audit.txt').read_text().splitlines()
assert saudit, 'Empty plateau end-strip kernel dependency audit'
for line in saudit:
    assert re.match(<THE PATTERN FIXED IN STEP 1(d)>, line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.PlateauSeparation.' + n for n in ('labelDifference', 'returnMask',
        'labelDifference_admissible', 'field_eq_toggle', 'returnMask_visitCount_zero',
        'returnMask_visitCount_one_zero', 'returnMask_not_companion', 'returnMask_visitCount_two_zero',
        'returnMask_off_origin_curves', 'field_shadow', 'visitCount_shadow', 'visited_shadow',
        'same_plateau_visited_eq', 'firstReturn_odd', 'lastReturn_even', 'firstReturn_ne_lastReturn',
        'nonempty_proper', 'end_strip_records_ne', 'collision_margin', 'collision_margin_odd',
        'collision_margin_exists', 'equal_visited_mem_plateau', 'end_strip_isolated', 'last_odd_return_mem',
        'last_odd_return_isolated', 'third_last_odd_return_mem', 'third_last_odd_return_isolated', 'H4_lower',
        'H4_unbounded', 'tour_H4_mono', 'tour_H4_unbounded', 'tour_H4_strict_increase', 'late_nonempty_plateau',
        'infinitely_many_isolated_odd_returns')):
    assert any(line.startswith("'" + name + "' ") for line in saudit), name
print(f'Proof-source scan passed for {len(separation)} plateau end-strip Lean files.')
print(f'Kernel dependency audit passed for {len(saudit)} plateau end-strip declarations.')
```
     (the 34 names: the two definitions and the 32 theorems of D2.)
     Dry-run this block's assertions against `A/separation_audit_dryrun.txt` (a scratch script that applies the same
     pattern and the same name list to the dry-run file, and the same source scan to the five files) BEFORE placing
     the verifier. If a docstring of a module trips the scan, STOP and tell me (the modules are final; I decide).

## Step 3 — refusal rehearsal on the scratch replica
Adapt `PREV/rehearse.py` (`lake` and `lean` shimmed to fail loudly; a COPY of the repository as described above, with
the NEW verifier and `scripts/plateau_separation/` in it). Cases: `EVIDENCE` unset (1); each of the two newly
protected archives `docs/m2_plateau_reduction_evidence` and `docs/m2_plateau_separation_audit_evidence` as plain
path, trailing slash, dot path, absolute path, symlink alias under `docs`, descendant through the alias, direct
descendant (14); each of the 75 earlier entries (75); an existing directory, an existing file, a dangling symlink, a
path outside `docs/`, `docs` itself (5): 95 refusals, each exit 2 with nothing built or written; then the control
(the genuine destination `docs/m2_plateau_end_strip_evidence` passes the guard and the shim stops the build): 96 in
all. The replica's docs-tree digest before and after the refusals must be equal. Log to
`A/refusal_rehearsal_log.txt`. (Take the counts from your own script's output, not from this paragraph.)

## Step 4 — the verification run (ONE process, low priority, alone in its command)
`EVIDENCE=docs/m2_plateau_end_strip_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_output.txt 2>&1`
with a clock line before and after (separate commands); run it in the background if it may exceed the Bash timeout
and wait for the completion notice. Expected: the previous run's lines (235 `Compiled TurmiteLean/Parity/…`, 9
`Compiled TurmiteLean/Highways/…`, 3 `Compiled TurmiteLean/Highways/Plateau/…`, the Parity, growth-clock and plateau
print lines as in `PREV/verify_parity_output.txt`) plus three `Compiled TurmiteLean/Highways/PlateauSeparation/…`
lines, their `#print axioms` info lines and the two new print lines; last line `verify_parity: PASS`. Record the exit
code, the line counts and every line containing `warning` or `error` (case-insensitive). If it fails: do NOT rerun
over the existing destination; move nothing; STOP and tell me (a rerun needs my go-ahead and a fresh destination
decision).

## Step 5 — identity and inclusion checks (write `A/scripts/inclusion_check.py`; model `PREV/inclusion_check.py`)
Against `PREV`: the SEVEN earlier outputs — `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt`,
`highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt`, `plateau_theorem_statements.txt`,
`plateau_kernel_axiom_audit.txt` — must be byte-identical in `EV` (compare the FILES byte for byte and report the
SHA-256 of each, both sides; the commission: "Check the actual files, not merely their counts."), and report from the
files themselves the figures the commission names: Parity 6,602 named signatures and 11,354 kernel records; growth
clock 88 and 419; plateau reduction 62 and 106. For the two new files report line counts, the number of
declarations, the foundation sets by count, public / private / generated / foreign-named counts, and that every
`#check` statement of your Phase 2 `conform_out.txt` for a public declaration agrees with
`plateau_separation_theorem_statements.txt`. After the run: `git --no-optional-locks status --porcelain`,
`git diff --name-only` (= `docs/m2_plateau_separation_audit_report.md` and `scripts/verify_parity.sh` only), and
`git diff --quiet` on each of the three generated `TheoremStatements.lean` files of the earlier stages.

## Step 6 — files you add to `EV` after the PASS (each copy command alone; verify by hash)
- `verify_parity_output.txt`; `verifier_runs.txt` (command, clock readings, exit code, key lines, SHA-256 of the nine
  verifier outputs, of the three modules, of the three `scripts/plateau_separation` files, of the verifier before
  and after the edit); `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); `rehearse.py`,
  `refusal_rehearsal_log.txt`; `inclusion_check.py`, `inclusion_check_output.txt`; the two dry-run outputs.
- `correction/`: every version of the appended section you drafted, the pinned bytes that were appended, the append
  script and its output, your quotation check.
- `phase2/`: `build_outputs.txt` (your three `build_<M>.txt` joined, each under a heading), `conform.lean.txt`,
  `conform_out.txt`, `scan.txt`, your Phase 2 scripts as written.
- `failures_and_reruns.txt`: every failed or repeated command, breach and harness display of this milestone so far,
  BY PARTY (yours from `A/failures.txt` and `A/conduct.txt`, with clock readings; mine from `IN3/my_failures.txt`,
  quoted as given and marked "as stated by the session"). Generated by a script kept beside it.
(My own evidence — the fixed-statement file and its output, my conformance checks, the review record's byte copy, the
nanoda audit — comes in a later phase from a folder of mine; do not copy anything of mine now.)

## Step 7 — `EV/theorem_correspondence.md` (commission section 10)
Generated by a script of yours from the modules, `plateau_separation_theorem_statements.txt` and
`plateau_separation_kernel_axiom_audit.txt` (no statement retyped; the script is kept beside the table). Parts:
1. One row per commission item, in the commission's order (§4 the derived facts about δ and M, the field relation,
   the visited-set relation; §5 the four endpoint facts, `end_strip_records_ne`, the collision margin in both forms;
   §6 the isolation theorem and its two corollaries; §7 each transition and the main conclusion): commission item |
   Lean name | module and line | exact hypotheses (every one; say which are oddness, order, membership, strip) |
   quantifiers of the conclusion | conclusion in words | relation to the commissioned form (`as commissioned` /
   `stronger: holds without the hypothesis …` / other) | foundations.
2. The two definitions as `#print` shows them and all elaborated statements in full, from
   `plateau_separation_theorem_statements.txt`.
3. Every helper lemma (public or private): name, statement, where used.
4. Inherited results each proof rests on (name, module, what it supplies), separated into: the classification and
   toggle results of the Parity library; the plateau-reduction results; the integrated growth-clock results; core
   Lean lemmas.
5. Short prose sections, exact and plain: **The two bounds** (why the field relation stops at offset 3 and the
   visited-set relation reaches offset 4; that no field relation at offset 4 is stated); **What the isolation
   theorem quantifies over** (all odd l, both orders; nothing about even l); **The chain to infinitude** (unbounded
   rank times → unbounded discovery-tour index → late strict increases → late nonempty plateaus → isolated odd
   returns, with the lemma for each arrow); **What is not proved** (the commission's four plain statements of
   section 10, verbatim in substance: infinitely many isolated odd returns does not mean every odd return is
   isolated; no density or frequency estimate; no algorithm for identifying such returns from permitted input;
   determination on R neither proved nor refuted; also: no propagation statement of section 8, no `ZeroWorkBound 0`,
   no sharper gap bound).

## Step 8 — state check and hand-back
`git --no-optional-locks status --porcelain`; `git diff --name-only`; nothing staged; the hash lists of `B` hold for
every tracked file except the two authorised modifications (hash non-Lean files yourself; for Lean files rely on
`git diff`); the report's first 34,059 bytes unchanged; `EV` contains no forbidden suffix, link or executable; list
`EV` with sizes.
Hand-back 3 (concise): first line `PHASE 3 COMPLETE: verifier PASS; evidence and correspondence table in place;
nothing staged` or `STOPPED: …`; then the verifier diff (numstat, the inserted lines, every removed line and where
it reappears), the dry-run findings (foreign names, the pattern chosen, the constant-list comparison), the rehearsal,
the run (times, exit, key lines), the identity results with hashes, the two new audit files in figures, the files
added to `EV`, every deviation from this brief, every failure, rerun, breach and harness display with its clock
reading, what you did not do. Do NOT start any other phase.
