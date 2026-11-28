# Regression controls: audit-name validation and destination guard of `scripts/verify_parity.sh`

The reproduction note of the controls of this milestone. Paths are relative to the evidence folder
`docs/m2_audit_names_guard_identity_anchor_e_evidence/`, except those beginning `scripts/` or `docs/` (relative to
the repository). The scripts are the final versions; the logs of record in `regression/` are their runs on the final
script; `regression/first_version/` holds the same scripts' runs on the first version of the script (identical except
for the spelling of one regular expression, see `process/subagent/`).

## The scripts
- `regression/guard_controls_nfa.py` — the destination guard. Builds a disposable replica (the script of the run and
  a `docs/` of stand-ins made by the script itself: one directory per name of the script's 80 reservations, the
  archive `docs/m2_plateau_terminal_sliding_evidence`, the unlisted completed archive
  `docs/m2_verifier_repair_terminal_contact_evidence`, two unlisted archives, an ordinary parent, an ordinary directory
  holding `toolchain.txt`, symlink aliases), never a copy of the real `docs/`. `lean` and `lake` are shims that log
  every call; `lake build` exits 97, so no toolchain starts. Every case runs against the baseline (`verify_parity.sh`
  of `6a1e91bf`) and the script under test, each from a freshly rebuilt replica (lifecycle sequences: one replica per
  sequence). It first establishes, by a lookup in the replica, whether its `docs/` folds letter case, records the
  file system (`mount`, `diskutil info`), and chooses the letter-case expectations from that observation. Cases a–h
  (the session's brief, after the commission's examples), the previous matrix g01–g16 (i), preserved handling
  (j = g01, g11), and two extra cases of the subagent's (d2: the ordinary upper-case parent with the reservation
  absent; f-upper-child: the unlisted archive in upper case).
- `regression/cs_mode_nfa.py` — the same, on a case-sensitive volume: creates a disposable image
  (`hdiutil create -size 64m -fs "Case-sensitive APFS"`), attaches it at an empty directory (`-nobrowse`), runs
  `guard_controls_nfa.py` with the whole replica on it, and detaches it at the end, also on failure.
- `regression/compare_modes_nfa.py` — compares the results files of the two modes (the same cases in both; per mode,
  every case whose outcome or standard error differs between the two versions; the table of the letter-case cases).
- `regression/audit_controls_nfa.py` — the terminal-sliding audit validation, in an isolated copy (the tracked files
  under `TurmiteLean/` and `scripts/`, the root, Lake's files, `lean-toolchain`, the four `docs/*.txt` files of
  `scripts/verify_preserved_milestones.py`; Lake's build directory cloned copy-on-write; fixtures only there, as Lean
  text in the script). `--observe-only`: the stage build and inventory of the R-both fixture, printing every new record
  exactly as Lean printed it. Full mode: R-both and R-forbidden (full runs of the entry point in the copy), B-pub and
  B-priv (real inventories through the baseline's and the repaired final check blocks, extracted byte for byte),
  R-ordinary (the previous milestone's two fixtures), R-labelled (labelled copies of the genuine R-both audit), N1b.
- `regression/compare_runs_v1_v2_nfa.py` — compares the runs on the first version with those on the final one.

## How to rerun (from the repository root; every WORKDIR, OUTDIR and IMAGE_DIR new and outside the repository)
    git show 6a1e91bf:scripts/verify_parity.sh > BASELINE_SH
    python3 -I docs/.../regression/guard_controls_nfa.py WORKDIR OUTDIR --repo . --baseline BASELINE_SH \
        --under-test scripts/verify_parity.sh --mode-label CI
    python3 -I docs/.../regression/cs_mode_nfa.py IMAGE_DIR OUTDIR -- docs/.../regression/guard_controls_nfa.py \
        --repo . --baseline BASELINE_SH --under-test scripts/verify_parity.sh --mode-label CS
    python3 -I docs/.../regression/compare_modes_nfa.py CI_RESULTS_JSON CS_RESULTS_JSON OUT_TXT
    python3 -I docs/.../regression/audit_controls_nfa.py WORKDIR --repo . --baseline BASELINE_SH \
        --under-test scripts/verify_parity.sh --old-evidence docs/m2_verifier_repair_terminal_contact_evidence \
        [--tracked-hashes LIST] [--observe-only] --form full
Run one at a time (the audit controls start Lean and Lake, always under `nice -n 19`).

## What they need
- Guard controls: `python3`, `/bin/sh`, `git` (status only); no Lean. Mode CS: macOS `hdiutil` and `diskutil`; no
  privileges were needed.
- Audit controls: the repository with a current `.lake/build` (cloned copy-on-write, so WORKDIR must lie on the same
  APFS volume as the repository); the pinned toolchain `leanprover/lean4:v4.34.1` installed for elan (the copy's
  `lake-manifest.json` lists no package, so nothing is fetched); `python3`, `git` (read only), `cp`, `diff`, `sh`,
  `nice`.

## How long (the runs of record)
- Guard, CI: 516 verifier runs in 40 s. Guard, CS: 516 runs in 40 s; the image was created in 1.0 s, attached in
  0.2 s and detached in 0.1 s.
- Audit (final script): 66 processes in 448 s, of which the full runs R-both 206.9 s and R-forbidden 203.6 s
  (`regression/audit/audit_controls_log.txt`); the observation run (`--observe-only`) took 15 s.

## What they leave behind
- Guard: WORKDIR/shims, WORKDIR/shimlogs, WORKDIR/home (the replica is deleted at the end); OUTDIR: the script as run,
  `filesystem.txt`, `guard_controls_log.txt`, `guard_controls_results.json`, `version_differences.txt`. Mode CS also
  `hdiutil_log.txt`, and the detached image file `IMAGE_DIR/nfa_cs.dmg` (64 MiB) with its empty mount directory.
- Audit: WORKDIR/iso (the isolated copy with its cloned build directory), `pristine/`, `states/` (each fixture state as
  a diff), `stage/`, `derived/` (labelled and not-edited evidence folders), `blocks/`, `runs/` (every child process's
  output), `iso_sources.sha256`, the script as run and `audit_controls_log.txt`.
- Nothing is written into the repository; every script compares `git status --porcelain` before and after.
