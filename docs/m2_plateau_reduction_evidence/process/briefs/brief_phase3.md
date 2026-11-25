# Brief — M2 plateau reduction: Phase 3 (verifier stage, run of record, identity checks, correspondence table)

Phase 2 is accepted. This brief continues `OPEN/brief_pr.md` and `IN2/go_ahead_phase2.md`: their paths, rules 1–16
and the commission stay in force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag
or any network use.

## What my review of Phase 2 found (act on the first two before anything else)
1. TWO MORE BREACHES of rule 2, neither in your Hand-back 2, both AFTER you had logged B1: a message with two Reads
   (`TurmiteLean/Highways/WordWalker.lean` and `GrowthClock.lean`, both issued 20:27:22 UTC), and a message with a
   Bash call and a Read (the failure log line and `TurmiteLean/Highways/Plateau/Geometry.lean`, both 20:42:30 UTC).
   Log them now in `A/conduct.txt` as B2 and B3, and correct its line "no further breach in Phase 2" by a new line.
   ONE tool call per message means exactly one, in every message, for the rest of this milestone.
2. The modules are accepted and FINAL (Geometry `4a5af720…`, Exponential `f11d052d…`, Polynomial `3ab408f6…`, the
   hashes of your hand-back). I read all three in full. My own conformance run agrees with yours: my 35
   propositions are closed by your theorems of the agreed names, the seven definitions equal my text by `rfl`, no
   foundation beyond `propext`, `Classical.choice`, `Quot.sound`.
3. Your two wording points on my edits were right. I changed both sentences in the appended, still uncommitted
   section, each by one edit of the report: line 27 of the section now ends "…at n = 0 the first reads H4(1) ≤ 0,
   which holds because H4(1) = 0 (the head occupies the origin at time 0), and A(t) ≥ 1 for every t."; line 43 now
   reads "Section 3.5 allows for a change of exponents in “It is equivalent, up to exponents, to the four other
   forms” [R:211], and its table row from “(EV) with q” [R:215] to “(G): Z(n) ≤ C·n^(q+1)” [R:215] states the loss
   of one." The report is now 343 lines, 57,755 bytes, sha256
   `406c8ffc868f09fd10c24bc009ffe593c166a7ce6e815dafd20e138092169492`; its first 47,242 bytes still have the
   committed sha256; the section as placed is `IN3/correction_section_v4_as_placed.md` (56 lines, 10,513 bytes,
   sha256 `0e9a314518790b24b165d792c6c634235177d808968df27300fcd6e9019552df`; my check: 30 tagged quotations, none
   failing; it differs from v3 on lines 27 and 43 only). STEP 0b below asks you to read these two sentences: nobody
   but me has read them yet.
4. A focused nanoda audit of the three modules was run by me BEFORE this brief was sent (one heavy process at a
   time: nothing of mine runs while you work). Its evidence comes into `EV` in a later phase, from a folder of mine.

## New paths
- `IN3` = `SP/pr_inputs_phase3` (read-only: this brief; `correction_section_v4_as_placed.md`; `my_failures.txt`, my
  own failures so far, to be quoted as given).
- `EV` = `REPO/docs/m2_plateau_reduction_evidence` (does NOT exist yet and must not: the verifier creates it).
- `PREV` = `REPO/docs/m2_growth_clock_integration_evidence` (the previous milestone's evidence: tracked, read-only,
  to become a protected archive; its `edit_verifier.py`, `rehearse.py`, `inclusion_check.py` are your models).

## Rule changes for Phase 3
- Git stays READ-ONLY. Nothing is staged.
- The three modules under `TurmiteLean/Highways/Plateau/` are FINAL: do not edit them.
- You may MODIFY exactly one further tracked file, `scripts/verify_parity.sh`, by the scripted edit of step 2. The
  verifier itself rewrites two tracked generated files, `scripts/parity/TheoremStatements.lean` and
  `scripts/highways/TheoremStatements.lean`; both must come out byte-identical (`git diff --quiet` on each) — if
  not, STOP. You may CREATE `scripts/plateau/` with the three files of step 1, and — only through the verifier
  run — `EV`, to which you add files only AFTER the run has passed.
- Every command that writes into `REPO` (a copy, a script that writes there, the verifier run) is ALONE in its
  command apart from the leading `cd`. Files are placed ONCE, writable (mode 644), never from a read-only source
  without `install -m 644`; nothing placed is overwritten later. If something placed turns out wrong: STOP and
  tell me; do not replace it.
- Replica rule: the refusal rehearsal runs on a scratch COPY under `A/replicas/rehearsal`, never on the repository.
  Make the copy with ONE `rsync -a` that excludes `.git`, `.lake`, `backups/`, `docs/postrelease_*` and the six
  closed Replay modules by name (excluded files are not read). Touch nothing else under `SP` outside `A`: older
  scratch replicas of earlier milestones exist there and must be left alone.
- Evidence files never end in `.lean`, `.olean`, `.ilean` or `.ndjson` (an inert copy of a Lean file is named
  `<name>.lean.txt`); no symbolic link; no executable bit.
- STOP and hand back (`STOPPED: …`) if: the verifier does not end with `verify_parity: PASS`; an identity or
  inclusion check fails; the plateau audit lists a name outside the pattern fixed in step 1(d); a kernel audit line
  names an axiom other than `propext`, `Classical.choice`, `Quot.sound`; any tracked file other than
  `scripts/verify_parity.sh` and `docs/m2_growth_clock_integration_report.md` differs from HEAD; you would have to
  change a module, a statement or an existing script other than as specified.

## Step 0 — preflight (read-only)
HEAD `d63245ca9a05aa0c9576e9ae7a532f96d553237b`, the branch, `git --no-optional-locks status --porcelain`, nothing
staged, `EV` absent, the three module hashes as in your Hand-back 2, the report's size and sha256 as in point 3
above. Clock line.

## Step 0b — your reading of my two changed sentences (before anything else is written)
Compare the last 10,513 bytes of the report with `IN3/correction_section_v4_as_placed.md` (they must be equal) and
with your v3 copy (lines 27 and 43 only may differ); run your `check_correction.py` on the placed section (output
`A/correction_check_v4.txt`); read the two changed sentences against the report lines they cite and the
commission. Report the result in Hand-back 3. If one of them is FALSE or unsupported, STOP and hand back: do not
edit the report yourself.

## Step 1 — three new files under `scripts/plateau/`, and a dry run of the audit
(a) `scripts/plateau/KernelAudit.lean` — the text of `scripts/highways/KernelAudit.lean` with exactly these
changes: the two imports become `import TurmiteLean.Highways.Plateau.Exponential` and
`import TurmiteLean.Highways.Plateau.Polynomial`; the comment says "plateau-reduction modules under
TurmiteLean/Highways/Plateau"; the filter (and its local name) uses the prefix `` `TurmiteLean.Highways.Plateau ``.
(b) `scripts/plateau/generate_plateau_statement_checks.py` — `scripts/highways/generate_highways_statement_checks.py`
with the smallest changes: the docstring; the glob `TurmiteLean/Highways/Plateau/*.lean`; the output
`scripts/plateau/TheoremStatements.lean`, beginning with the two import lines of (a) and the comment
`-- Generated by generate_plateau_statement_checks.py; full implicit parameters included.`; the final print
`Prepared signatures for {len(names)} named plateau-reduction declarations.` If its declaration regex or scope
parsing misses a public declaration of the three modules (compare with your Phase 2 list), extend it minimally and
report.
(c) `scripts/plateau/TheoremStatements.lean` — generated by (b); run (b) once (alone in its command).
(d) Dry run, before any verifier edit (a check of mine learnt the hard way: the audit selects by DEFINING MODULE,
so on-demand auxiliary constants of imported definitions can appear under foreign names):
`nice -n 19 lake env lean scripts/plateau/KernelAudit.lean > A/plateau_audit_dryrun.txt` and
`nice -n 19 lake env lean scripts/plateau/TheoremStatements.lean > A/plateau_statements_dryrun.txt` (one at a
time). List every audited name that does not begin `TurmiteLean.Highways.Plateau.` or
`_private.TurmiteLean.Highways.Plateau.`, with the module-level reason for it (which proof step created it).
The pattern of step 2(vi) is then fixed as narrowly as this real output allows: if there is no foreign name, use
`^'(_private\.)?TurmiteLean\.Highways\.Plateau\.[^ ]+' (…)$`; if there are foreign names under
`TurmiteLean.Highways.` or `TurmiteLean.Parity.`, widen to `TurmiteLean\.(Highways|Parity)\.` and say so in a
comment exactly as the growth-clock stage does; a name outside `TurmiteLean` is a STOP (show me the line).

## Step 2 — the scripted edit of `scripts/verify_parity.sh`
Write `A/scripts/edit_verifier.py` (model: `PREV/edit_verifier.py`). It reads the tracked verifier, asserts that
every anchor occurs exactly once, applies the six insertions below, writes the result to `A/verify_parity.sh.new`,
and prints a unified diff. Then: `sh -n` on the new file; keep `A/verify_parity.sh.before` (a copy of the tracked
file); place the new file by ONE command (alone); `cmp` against the A copy; `git diff --numstat --
scripts/verify_parity.sh`. Only insertions and the rewording of the two comment sentences named in (i) and (iv);
no existing check, list entry or line of logic is removed or reordered.
 (i) Header comment, milestone list: `… m6-stage13-reachability-exclusion and m2-growth-clock-integration
     milestones).` becomes `… m6-stage13-reachability-exclusion, m2-growth-clock-integration and
     m2-plateau-reduction milestones).` (re-wrapped as the neighbouring lines are).
 (ii) Header comment, the documented list of historical archives: after `docs/m6_nanoda_audit_record_evidence`
     add `docs/m2_growth_clock_integration_evidence`.
 (iii) The Python list `historical`: append `'docs/m2_growth_clock_integration_evidence'` (75 entries afterwards).
 (iv) Header comment, the paragraph beginning `# Verification:`: before the sentence
     `# Nothing outside turmite-lean is read or written.` add
     `# It then builds the two roots of the plateau-reduction modules under TurmiteLean/Highways/Plateau, compiles`
     `# each of them, and writes their kernel dependency audit (by defining module, private constants included)`
     `# and their signatures as evidence (plateau_kernel_axiom_audit.txt, plateau_theorem_statements.txt); the scan`
     `# and the audit checks cover them as well.`
 (v) Directly after the line
     `lake env lean scripts/highways/TheoremStatements.lean > "$EVIDENCE/highways_theorem_statements.txt"`:
```sh
lake build TurmiteLean.Highways.Plateau.Exponential TurmiteLean.Highways.Plateau.Polynomial
for module in Geometry Exponential Polynomial; do
  lake env lean "TurmiteLean/Highways/Plateau/$module.lean"
  echo "Compiled TurmiteLean/Highways/Plateau/$module.lean"
done
python3 scripts/plateau/generate_plateau_statement_checks.py
lake env lean scripts/plateau/KernelAudit.lean > "$EVIDENCE/plateau_kernel_axiom_audit.txt"
lake env lean scripts/plateau/TheoremStatements.lean > "$EVIDENCE/plateau_theorem_statements.txt"
```
 (vi) In the embedded Python block, directly before the line
     `print(f'Proof-source scan passed for {len(highways)} growth-clock Lean files.')`:
```python
plateau = [*Path('TurmiteLean/Highways/Plateau').glob('*.lean'), *Path('scripts/plateau').glob('*.lean')]
for path in plateau:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
paudit = Path(os.environ['EVIDENCE'] + '/plateau_kernel_axiom_audit.txt').read_text().splitlines()
assert paudit, 'Empty plateau-reduction kernel dependency audit'
for line in paudit:
    assert re.match(<THE PATTERN FIXED IN STEP 1(d)>, line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.Plateau.' + n for n in ('firstReturn', 'lastReturn', 'footprint',
        'EqualVisitedBound', 'GapBound', 'ZeroWorkBound', 'TimeAreaBound', 'finish_eq_T_firstReturn',
        'start_eq_T_lastReturn', 'zeroGap_eq', 'footprint_nodup', 'footprint_length', 'mem_footprint',
        'area_of_mem_interval', 'area_eq_iff_mem_interval', 'area_eq_iff_presented', 'plateau_correspondence',
        'firstReturn_le_lastReturn_succ', 'empty_iff_same_tour', 'empty_no_return', 'singleton_return',
        'proper_interval', 'zeroGap_eq_zero_iff', 'presenting_length', 'equal_visited_same_plateau',
        'odd_collision_same_plateau', 'zeroGap_lt', 'Z_zero', 'three_Z_lt', 'first_hits_le',
        'time_lt_area_exp', 'gap_of_equalVisited', 'equalVisited_of_gap', 'zeroWork_of_gap', 'gap_of_zeroWork',
        'timeArea_of_zeroWork', 'zeroWork_of_timeArea', 'equalVisitedBound_iff_gapBound',
        'gapBound_imp_zeroWorkBound', 'zeroWorkBound_imp_gapBound', 'zeroWorkBound_iff_timeAreaBound',
        'polynomial_bounds_equivalent')):
    assert any(line.startswith("'" + name + "' ") for line in paudit), name
print(f'Proof-source scan passed for {len(plateau)} plateau-reduction Lean files.')
print(f'Kernel dependency audit passed for {len(paudit)} plateau-reduction declarations.')
```
     (the 42 names: the seven definitions and the 35 theorems of D2.)
     Dry-run this block's assertions against `A/plateau_audit_dryrun.txt` (a scratch script that applies the same
     pattern and the same name list to the dry-run file) BEFORE placing the verifier.
     Note on the word `axiom` in the scan: a module docstring that says "no new axiom" would trip it — check the
     three modules' text against the scan's regex in the dry run; if a docstring trips it, STOP and tell me (the
     modules are final; I decide).

## Step 3 — refusal rehearsal on the scratch replica
Adapt `PREV/rehearse.py` (`lake` and `lean` shimmed to fail loudly; a COPY of the repository as described above,
with the NEW verifier and `scripts/plateau/` in it). Cases: `EVIDENCE` unset (1); the newly protected archive
`docs/m2_growth_clock_integration_evidence` as plain path, trailing slash, dot path, absolute path, symlink alias
under `docs`, descendant through the alias, direct descendant (7); each of the 74 earlier entries (74); an existing
directory, an existing file, a dangling symlink, a path outside `docs/`, `docs` itself (5): 87 refusals, each exit
2 with nothing built or written; then the control (the genuine destination `docs/m2_plateau_reduction_evidence`
passes the guard and the shim stops the build): 88 in all. The replica's docs-tree digest before and after the
refusals must be equal. Log to `A/refusal_rehearsal_log.txt`.

## Step 4 — the verification run (ONE process, low priority, alone in its command)
`EVIDENCE=docs/m2_plateau_reduction_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_output.txt 2>&1`
with a clock line before and after (separate commands); run it in the background if it may exceed the Bash timeout
and wait for the completion notice. Expected: the previous run's lines (235 `Compiled TurmiteLean/Parity/…`, 9
`Compiled TurmiteLean/Highways/…`, 6,602 signatures, 11,354 kernel records, `Preserved all 548 baseline named
signatures and 1198 kernel dependency records.`, 88 signatures and 419 kernel records for the growth clock) plus
three `Compiled TurmiteLean/Highways/Plateau/…` lines, their `#print axioms` info lines and the two new print
lines; last line `verify_parity: PASS`. Record the exit code, the line counts and every line containing `warning`
or `error` (case-insensitive). If it fails: do NOT rerun over the existing destination; move nothing; STOP and
report (a rerun needs my go-ahead).

## Step 5 — identity and inclusion checks (write `A/scripts/inclusion_check.py`; model `PREV/inclusion_check.py`)
Against `PREV`: the five earlier outputs — `theorem_statements.txt`, `kernel_axiom_audit.txt`, `toolchain.txt`,
`highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt` — must be byte-identical in `EV` (report the
SHA-256 of each, both sides), and, in the inclusion form, every previous signature block and every previous kernel
record must be present unchanged (Parity: 6,602 / 11,354; growth clock: 88 / 419; the baseline 548 / 1,198). For
the two new files report line counts, the number of declarations, the axiom sets by count, public / private /
foreign-named counts, and that every `#check` statement of your Phase 2 `conform_out.txt` for a public declaration
agrees with `plateau_theorem_statements.txt`. After the run: `git --no-optional-locks status --porcelain`,
`git diff --name-only` (= `docs/m2_growth_clock_integration_report.md` and `scripts/verify_parity.sh` only).

## Step 6 — files you add to `EV` after the PASS (each copy command alone; verify by hash)
- `verify_parity_output.txt`; `verifier_runs.txt` (command, clock readings, exit code, key lines, SHA-256 of the
  seven verifier outputs, of the three modules, of the three `scripts/plateau` files, of the verifier before and
  after the edit); `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); `rehearse.py`,
  `refusal_rehearsal_log.txt`; `inclusion_check.py`, `inclusion_check_output.txt`; the two dry-run outputs.
- `correction/`: every version of the correction section you drafted, the pinned bytes that were appended, the
  append script and its output, your quotation check.
- `phase2/`: `build_outputs.txt` (your three `build_<M>.txt` joined, each under a heading), `conform.lean.txt`,
  `conform_out.txt`, `scan.txt`, your Phase 2 scripts as written.
- `failures_and_reruns.txt`: every failed or repeated command, breach and harness display of this milestone, BY
  PARTY (yours from `A/failures.txt` and `A/conduct.txt`, with clock readings; mine from `IN3/my_failures.txt`,
  quoted as given). Generated by a script kept beside it.
(My own evidence — the fixed-statement file and its output, my conformance and scope checks, the nanoda audit —
comes in a later phase from a folder of mine; do not copy anything of mine now.)

## Step 7 — `EV/theorem_correspondence.md` (commission section 9: exact assumptions and exponent changes)
Generated by a script of yours from the modules, `plateau_theorem_statements.txt` and
`plateau_kernel_axiom_audit.txt` (no statement retyped; the script is kept beside the table). Parts:
1. One row per commission item, in the commission's order (§3 names and endpoint identities; §4A; §4B with its
   three cases and the zero-gap warning; §4C with the conditional corollary; §5 each bound; §6 A–E and the
   explicit-constant lemmas): commission item | Lean name | module and line | exact hypotheses (every one, with
   positivity conditions) | conclusion in words | constant produced from constant given | exponent change |
   relation to the commissioned form (`as commissioned` / `stronger: holds without the hypothesis …` / other) |
   axioms.
2. The seven definitions as `#print` shows them and all elaborated statements in full, from
   `plateau_theorem_statements.txt`.
3. Every helper lemma (public or private): name, statement, where used.
4. Inherited results each proof rests on (name, module, what it supplies), separated into: integrated growth-clock
   results (previous milestone), library results of the baseline (e.g. `equal_visited_returns_duration_lt`,
   `equal_visited_returns_index_pos`, `returnTime_lt_of_lt`), core Lean lemmas.
5. Three short prose sections, exact and plain: **Zero, empty and singleton cases** (rank 0, return 0, n = 0,
   a_m > b_m, a_m = b_m, a_m < b_m, and why `zeroGap m = 0` does not mean an empty interval); **Exponent and
   constant losses** (which directions keep the exponent, which lose one, where p ≥ 1 is needed, and that the
   three existential properties are equivalent while the exponent is not preserved round trip); **What is not
   proved** (no predicate of §6 is proved or refuted; determination is neither proved nor refuted; the corollary
   C3 asserts no pair).

## Step 8 — state check and hand-back
`git --no-optional-locks status --porcelain`; `git diff --name-only`; nothing staged; the hash lists of `B` hold
for every tracked file except the two authorised modifications (hash non-Lean files yourself; for Lean files rely
on `git diff`); the report's first 47,242 bytes unchanged; `EV` contains no forbidden suffix, link or executable;
list `EV` with sizes.
Hand-back 3 (concise): first line `PHASE 3 COMPLETE: verifier PASS; evidence and correspondence table in place;
nothing staged` or `STOPPED: …`; then the verifier diff (numstat and the inserted lines), the dry-run findings
(foreign names, the pattern chosen), the rehearsal, the run (times, exit, key lines), the identity and inclusion
results with hashes, the two new audit files in figures, the files added to `EV`, every deviation from this brief,
every failure, rerun, breach and harness display with its clock reading, what you did not do. Do NOT start any
other phase.
