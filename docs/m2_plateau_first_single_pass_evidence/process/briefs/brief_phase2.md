# Brief — M2 plateau first single pass: Phase 2 (audit stage, run of record, identity checks, correspondence table)

Phase 1 is accepted. This brief continues `OPEN/brief_fsp.md`: its paths, rules 1–16 and the commission stay in
force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag or any network use.

## What my review of Phase 1 found
1. My script audit of your Phase 1 (submitted tool inputs only, from a copy of your record made at 15:35:11 GMT):
   129 tool calls (63 Bash, 22 Edit, 28 Read, 15 Write, the hand-back); ONE message with two tool calls (two Edits —
   your own report of the rule 2 breach); no error-flagged result; every Bash command with the leading `cd` and no
   other; no network; no git write; your Writes and Edits outside `A` are exactly the four module files. It agrees
   with your hand-back. From here on: one tool call per message, without exception.
2. The modules are accepted and FINAL: LocalLaws `122c92e251d8afca955b5e9b969b7b7c33236774db7a2967afcc1dac321386ce`,
   Contact `850bacfae50a1eb8e337810dbce19323f1de44b7eb999b9a21c00f5e362cabbf`, StoppedShadow
   `97fe2fb25f33f6ff58c8686326f1f95a92de10c057d25322fe4335078f62b9f4`, Bounds
   `48e0abf53ef6907f406d9eca27e57f2e2092938f35b1a5fb91ea85698666971a` (the hashes of your hand-back; my own reading at
   15:35:19 GMT gives the same). I read all four in full and have no finding against a proof or a docstring. My own
   conformance run (15:36:13–15:36:16 GMT, exit 0, no error or warning line) agrees with yours: my 30 propositions are
   closed by your theorems of the agreed names, the two definitions equal my text by `rfl`, and the 32 names rest on
   `propext`, `Classical.choice` and `Quot.sound` only. `parity_add_one_ne`, which `Contact.lean` names as inherited,
   is `TurmiteLean/Parity/CertificateUniqueness.lean:51`.
3. A focused exporter and nanoda check of the four modules was run by me BEFORE this brief was sent (15:36:41–15:39:52
   GMT; one heavy process at a time: nothing of mine runs while you work). In its fresh isolated build the four
   modules define 61 constants (Bounds 26, Contact 14, LocalLaws 10, StoppedShadow 11; 59 theorems, 2 definitions, no
   private one) — the figures of your inventory — and the 61 constants as Lake built them in the repository are
   identical, in type, value and remaining data, to the fresh ones (your note that Lake did not rebuild `Bounds` after
   the last `StoppedShadow` build is therefore without consequence for the objects). Its evidence comes into `EV` in a
   later phase, from a folder of mine.
4. Two omissions of my Phase 1 brief, recorded as mine (`IN2/my_failures.txt`): it did not pass on the commission's
   "Read its AGENTS.md" (you read it on your own account; I had read it at 14:40 GMT), and it named §§1–4 and 8 of the
   specification where the commission names §§2, 3.1–3.3, 4 and 8.
5. Your inventory shows no constant outside the namespace and no private one. Unless the dry run of step 1(d) shows
   otherwise, the pattern of step 2(vi) is therefore the narrowest one, WITHOUT the optional private prefix:
   `^'TurmiteLean\.Highways\.PlateauFirstContact\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$`.

## New paths
- `IN2` = `SP/fsp_inputs_phase2` (read-only: this brief; `my_failures.txt`, my own failures so far, to be quoted as
  given).
- `EV` = `REPO/docs/m2_plateau_first_single_pass_evidence` (does NOT exist yet and must not: the verifier creates
  it; place nothing there before the run of record has passed).
- `PREV` = `REPO/docs/m2_plateau_end_strip_evidence` (the previous Lean milestone's evidence: tracked, read-only, to
  become a protected archive). Rule 8 is widened for exactly these files of it, your models and the comparison
  targets: `edit_verifier.py`, `rehearse.py`, `inclusion_check.py`, `dryrun_block_vi.py`, `dryrun_analysis.py`,
  `make_verifier_runs.py`, `make_theorem_correspondence.py`, `make_failures_and_reruns.py`,
  `verify_parity_output.txt`, and the nine verifier outputs `toolchain.txt`, `theorem_statements.txt`,
  `kernel_axiom_audit.txt`, `highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt`,
  `plateau_theorem_statements.txt`, `plateau_kernel_axiom_audit.txt`, `plateau_separation_theorem_statements.txt`,
  `plateau_separation_kernel_axiom_audit.txt`. Nothing else under `docs/` is opened, listed or searched, in `PREV`
  or elsewhere, beyond the files rule 8 already names.

## Rule changes for Phase 2
- Git stays READ-ONLY. Nothing is staged.
- The four modules under `TurmiteLean/Highways/PlateauFirstContact/` are FINAL: do not edit them.
- You may MODIFY exactly one tracked file, `scripts/verify_parity.sh`, by the scripted edit of step 2. The verifier
  itself rewrites four tracked generated files, `scripts/parity/TheoremStatements.lean`,
  `scripts/highways/TheoremStatements.lean`, `scripts/plateau/TheoremStatements.lean` and
  `scripts/plateau_separation/TheoremStatements.lean`; all four must come out byte-identical (`git diff --quiet` on
  each) — if not, STOP. You may CREATE `scripts/plateau_first_contact/` with the three files of step 1, and — only
  through the verifier run — `EV`, to which you add files only AFTER the run has passed.
- Every command that writes into `REPO` (a copy, a script that writes there, the verifier run) is ALONE in its
  command apart from the leading `cd`. Files are placed ONCE, writable (mode 644), never from a read-only source
  without `install -m 644`; nothing placed is overwritten later. If something placed turns out wrong: STOP and tell
  me; do not replace it.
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
HEAD `6abe849ab7f31281c243b54ba07cc4b7cec383d1`, the branch, `git -C … --no-optional-locks status --porcelain`,
nothing staged, `EV` absent, the four module hashes as in your Hand-back 1, the tracked verifier's size, line count
and sha256. Clock line.

## Step 1 — three new files under `scripts/plateau_first_contact/`, and a dry run of the audit
(a) `scripts/plateau_first_contact/KernelAudit.lean` — the text of `scripts/plateau_separation/KernelAudit.lean` with
exactly these changes: the project import becomes `import TurmiteLean.Highways.PlateauFirstContact.Bounds`; the
comment says "plateau first-contact modules under TurmiteLean/Highways/PlateauFirstContact"; the filter (and its
local name) uses the prefix `` `TurmiteLean.Highways.PlateauFirstContact `` (`Name.isPrefixOf` compares components,
so the modules `TurmiteLean.Highways.PlateauSeparation.*` and `TurmiteLean.Highways.Plateau.*` are not matched:
confirm it in the dry run — the audit must list NO constant of an earlier module).
(b) `scripts/plateau_first_contact/generate_plateau_first_contact_statement_checks.py` —
`scripts/plateau_separation/generate_plateau_separation_statement_checks.py` with the smallest changes: the
docstring; the glob `TurmiteLean/Highways/PlateauFirstContact/*.lean`; the output
`scripts/plateau_first_contact/TheoremStatements.lean`, beginning with the import line of (a) and the comment
`-- Generated by generate_plateau_first_contact_statement_checks.py; full implicit parameters included.`; the final
print `Prepared signatures for {len(names)} named plateau-first-contact declarations.` If its declaration regex or
scope parsing misses a public declaration of the four modules (compare with your Phase 1 list) or picks up a
private one that `#check @…` cannot name, extend it minimally and report.
(c) `scripts/plateau_first_contact/TheoremStatements.lean` — generated by (b); run (b) once (alone in its command).
(d) Dry run, before any verifier edit:
`nice -n 19 lake env lean scripts/plateau_first_contact/KernelAudit.lean > A/first_contact_audit_dryrun.txt` and
`nice -n 19 lake env lean scripts/plateau_first_contact/TheoremStatements.lean > A/first_contact_statements_dryrun.txt`
(one at a time). List every audited name that does not begin `TurmiteLean.Highways.PlateauFirstContact.` or
`_private.TurmiteLean.Highways.PlateauFirstContact.`, with the module-level reason for it (which proof step created
it). The pattern of step 2(vi) is then fixed as narrowly as this real output allows: if there is no foreign name,
use `^'(_private\.)?TurmiteLean\.Highways\.PlateauFirstContact\.[^ ]+' (…)$`; if there are foreign names under
`TurmiteLean.Highways.` or `TurmiteLean.Parity.`, widen the name part to exactly the namespaces that occur and say
so in a comment as the growth-clock stage does; a name outside `TurmiteLean` is a STOP (show me the line). Report
from the dry run how many of the audited names are public named declarations of the four modules, how many are
generated auxiliary constants (names with `._proof_`, `.match_`, `.eq_` and the like) and how many are private, and
compare the audit's name list with your Phase 1 inventory (equal as sets, or say what differs); I compare it with my
own inventory of the freshly built modules afterwards.

## Step 2 — the scripted edit of `scripts/verify_parity.sh` (ADDITIVE; the commission: "An additive verifier stage or a separate driver may run the new checks.")
Write `A/scripts/edit_verifier.py` (model: `PREV/edit_verifier.py`). It reads the tracked verifier, asserts its
sha256 and that every anchor occurs exactly once, applies the six insertions below, writes the result to
`A/verify_parity.sh.new`, and prints a unified diff. Then: `sh -n` on the new file; keep `A/verify_parity.sh.before`
(a copy of the tracked file); place the new file by ONE command (alone); `cmp` against the A copy;
`git -C … diff --numstat -- scripts/verify_parity.sh`. Only insertions and the rewording of the comment sentences
named in (i), (ii) and (iv); no existing check, list entry or line of logic is removed or reordered; every line that
the diff shows as removed must reappear, extended, among the added lines (say which).
 (i) Header comment, milestone list: `… m2-growth-clock-integration, m2-plateau-reduction and` /
     `# m2-plateau-end-strip milestones).` becomes `… m2-growth-clock-integration, m2-plateau-reduction,
     m2-plateau-end-strip and m2-plateau-first-single-pass milestones).` (re-wrapped as the neighbouring lines are).
 (ii) Header comment, the documented list of historical archives: after `docs/m2_plateau_separation_audit_evidence`
     add `docs/m2_plateau_end_strip_evidence` and `docs/m2_plateau_first_contact_evidence`.
 (iii) The Python list `historical`: append `'docs/m2_plateau_end_strip_evidence'` and
     `'docs/m2_plateau_first_contact_evidence'` (79 entries afterwards; count them from the file).
 (iv) Header comment, the paragraph beginning `# Verification:`: the sentence beginning
     `# Last it builds the root of the plateau end-strip modules` keeps its text with `Last` replaced by `Then`, and
     before the sentence `# Nothing outside turmite-lean is read or written.` add
     `# Last it builds the root of the plateau first-contact modules under TurmiteLean/Highways/PlateauFirstContact,`
     `# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated`
     `# constants included) and their signatures as evidence (plateau_first_contact_kernel_axiom_audit.txt,`
     `# plateau_first_contact_theorem_statements.txt); the scan and the audit checks cover them as well.`
 (v) Directly after the line
     `lake env lean scripts/plateau_separation/TheoremStatements.lean > "$EVIDENCE/plateau_separation_theorem_statements.txt"`:
```sh
lake build TurmiteLean.Highways.PlateauFirstContact.Bounds
for module in LocalLaws Contact StoppedShadow Bounds; do
  lake env lean "TurmiteLean/Highways/PlateauFirstContact/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauFirstContact/$module.lean"
done
python3 scripts/plateau_first_contact/generate_plateau_first_contact_statement_checks.py
lake env lean scripts/plateau_first_contact/KernelAudit.lean > "$EVIDENCE/plateau_first_contact_kernel_axiom_audit.txt"
lake env lean scripts/plateau_first_contact/TheoremStatements.lean > "$EVIDENCE/plateau_first_contact_theorem_statements.txt"
```
 (vi) In the embedded Python block, directly before the line
     `print(f'Proof-source scan passed for {len(separation)} plateau end-strip Lean files.')`:
```python
contact = [*Path('TurmiteLean/Highways/PlateauFirstContact').glob('*.lean'),
           *Path('scripts/plateau_first_contact').glob('*.lean')]
for path in contact:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
caudit = Path(os.environ['EVIDENCE'] + '/plateau_first_contact_kernel_axiom_audit.txt').read_text().splitlines()
assert caudit, 'Empty plateau first-contact kernel dependency audit'
for line in caudit:
    assert re.match(<THE PATTERN FIXED IN STEP 1(d)>, line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.PlateauFirstContact.' + n for n in ('SinglePass', 'FirstSinglePass',
        'lapSymbols_toggleOn_iff', 'rotorOf_lapSymbols_toggleOn_ne_iff', 'no_double_pass_of_H1',
        'returnMask_nonempty', 'mask_cell_single_pass', 'single_pass_in_interval', 'firstSinglePass_exists',
        'firstSinglePass_unique', 'firstSinglePass_lt', 'firstSinglePass_three_le', 'zero_below',
        'field_shadow_upto', 'visitCount_shadow_upto', 'visited_shadow_upto', 'mask_not_double_at',
        'mask_positive_iff_singlePass', 'rotor_break', 'no_toggle_after', 'label_shadow_upto',
        'labelDifference_shift', 'first_single_pass_shadow', 'labelDifference_zero_on_gamma', 'gap_bound',
        'gap_bound_parity', 'gap_six', 'margin_bound', 'margin_bound_parity', 'margin_five',
        'contact_bounds_exists', 'first_single_pass_contact')):
    assert any(line.startswith("'" + name + "' ") for line in caudit), name
print(f'Proof-source scan passed for {len(contact)} plateau first-contact Lean files.')
print(f'Kernel dependency audit passed for {len(caudit)} plateau first-contact declarations.')
```
     (the 32 names: the two definitions and the 30 theorems of D2.)
     Dry-run this block's assertions against `A/first_contact_audit_dryrun.txt` (a scratch script that applies the
     same pattern and the same name list to the dry-run file, and the same source scan to the six files) BEFORE
     placing the verifier. If a docstring of a module trips the scan, STOP and tell me (the modules are final; I
     decide).
I wrote the texts of (iv), (v) and (vi) above; you insert them. Say so wherever a text describes who did what.

## Step 3 — refusal rehearsal on the scratch replica
Adapt `PREV/rehearse.py` (`lake` and `lean` shimmed to fail loudly; a COPY of the repository as described above, with
the NEW verifier and `scripts/plateau_first_contact/` in it). Cases: `EVIDENCE` unset; each of the two newly
protected archives `docs/m2_plateau_end_strip_evidence` and `docs/m2_plateau_first_contact_evidence` as plain path,
trailing slash, dot path, absolute path, symlink alias under `docs`, descendant through the alias, direct
descendant; each of the 77 earlier entries; an existing directory, an existing file, a dangling symlink, a path
outside `docs/`, `docs` itself: each a refusal with exit 2 and nothing built or written; then the control (the
genuine destination `docs/m2_plateau_first_single_pass_evidence` passes the guard and the shim stops the build). The
replica's docs-tree digest before and after the refusals must be equal. Log to `A/refusal_rehearsal_log.txt`. (Take
the counts from your own script's output, not from this paragraph.)

## Step 4 — the verification run (ONE process, low priority, alone in its command)
`EVIDENCE=docs/m2_plateau_first_single_pass_evidence nice -n 19 sh scripts/verify_parity.sh > A/verify_parity_output.txt 2>&1`
with a clock line before and after (separate commands); run it in the background if it may exceed the Bash timeout
and wait for the completion notice. Expected: the previous run's lines (as in `PREV/verify_parity_output.txt`) plus
four `Compiled TurmiteLean/Highways/PlateauFirstContact/…` lines, their `#print axioms` info lines and the two new
print lines; last line `verify_parity: PASS`. Record the exit code, the line counts and every line containing
`warning` or `error` (case-insensitive). If it fails: do NOT rerun over the existing destination; move nothing; STOP
and tell me (a rerun needs my go-ahead and a fresh destination decision).

## Step 5 — identity and inclusion checks (write `A/scripts/inclusion_check.py`; model `PREV/inclusion_check.py`)
Against `PREV`: the NINE inherited outputs — `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt`,
`highways_theorem_statements.txt`, `highways_kernel_axiom_audit.txt`, `plateau_theorem_statements.txt`,
`plateau_kernel_axiom_audit.txt`, `plateau_separation_theorem_statements.txt`,
`plateau_separation_kernel_axiom_audit.txt` — must be byte-identical in `EV` (the commission: "compare the nine
inherited outputs byte for byte with docs/m2_plateau_end_strip_evidence/"; compare the FILES and report the SHA-256
of each, both sides), and report from the files themselves the figures: Parity named signatures and kernel records;
growth clock; plateau reduction; plateau end strip (my notes expect 6,602 / 11,354; 88 / 419; 62 / 106; 37 / 101 —
take the numbers from the files). For the two new files report line counts, the number of declarations, the
foundation sets by count, public / private / generated / foreign-named counts, and that every `#check` statement of
your Phase 1 `conform_out.txt` for a public declaration agrees with `plateau_first_contact_theorem_statements.txt`.
After the run: `git -C … --no-optional-locks status --porcelain`, `git -C … diff --name-only`
(= `scripts/verify_parity.sh` only), and `git -C … diff --quiet` on each of the four generated
`TheoremStatements.lean` files of the earlier stages.

## Step 6 — files you add to `EV` after the PASS (each copy command alone; verify by hash)
- `verify_parity_output.txt`; `verifier_runs.txt` (command, clock readings, exit code, key lines, SHA-256 of the
  eleven verifier outputs, of the four modules, of the three `scripts/plateau_first_contact` files, of the verifier
  before and after the edit); `edit_verifier.py`, `edit_verifier_output.txt` (with the diff); `rehearse.py`,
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

## Step 7 — `EV/theorem_correspondence.md` (the commission: "map each target to its checked declaration, give its hypotheses and exact offset range")
Generated by a script of yours from the modules, `plateau_first_contact_theorem_statements.txt` and
`plateau_first_contact_kernel_axiom_audit.txt` (no statement retyped; the script is kept beside the table). Parts:
1. One row per commission target, in the commission's order (§2 the two laws and the H1 lemma; §3 ∃ x, M x, the
   single pass in [i, j), the least τ with i + τ < j and 3 ≤ τ; §4 `first_single_pass_shadow` and each of the eight
   clauses, the first geometric contact, no toggle mask at τ + 1, the label identity in both forms; §5 the common
   rank, the two inequalities, the two parity forms, the recovered 6 and 5): commission target | Lean name | module
   and line | exact hypotheses (every one; say which are oddness, order, data equality, least-witness, rank and
   membership) | the exact offset range of the conclusion (`k < τ`, `k ≤ τ`, `k ≤ τ + 1`, `at τ`, `at τ + 1`, or
   none) | conclusion in words | relation to the commissioned form (`as commissioned` / `stronger: holds without the
   hypothesis …` / `the session's addition` / other) | foundations.
2. The two definitions as `#print` shows them and all elaborated statements in full, from
   `plateau_first_contact_theorem_statements.txt`.
3. Every helper lemma (public or private): name, statement, where used.
4. Inherited results each proof rests on (name, module, what it supplies), separated into: the Parity library; the
   plateau end-strip modules; the plateau-reduction module; core Lean lemmas.
5. Short prose sections, exact and plain: **The offsets** (field relation and visit counts to τ; visited sets and
   labels to τ + 1; the rotor statement at τ + 1 only; why the visited sets and the labels reach one offset further
   than the fields); **What the least witness is** (chosen from the lower segment alone; unique; every clause is
   about the same τ); **What is conditional** (every theorem of `Contact`, `StoppedShadow` and `Bounds` that has a
   collision hypothesis says nothing unless a collision exists; none shows that one exists or that none does);
   **What is not proved** (in substance, from the commission's last paragraph of section 6: shifted-record
   classification, support-component persistence and terminal sliding are deferred; a shifted discrepancy gives no
   contradiction to the original data equality; collision existence and determination on R remain open; later
   admissibility of δ is not shown).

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
