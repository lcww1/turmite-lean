# Regression controls for the two repairs of `scripts/verify_parity.sh`

Two scripts, written for `python3 -I`. Each takes an EMPTY (or not yet existing) working directory as its first argument,
writes only beneath it, prints a table of expectations met / not met, writes its log there, and exits non-zero if any
expectation is not met. Neither script changes the repository: they read it (file copies, `git -C <repo> ls-files`,
`git -C <repo> --no-optional-locks status --porcelain` before and after, asserted equal).

## `guard_controls.py` — the evidence-destination guard (finding 1)

    python3 -I guard_controls.py WORKDIR --repo /Users/liamwelsh/Claude/turmite-lean \
        --baseline <verify_parity.sh as committed at e14d1e05> --under-test <repaired verify_parity.sh>

* Builds, in `WORKDIR/replica/`, a disposable replica: `scripts/verify_parity.sh` (the version of the run) and a `docs/` of
  STAND-INS made by the script (never a copy of the real `docs/`): one small directory per reserved name of the script's own
  list (80), `docs/m2_plateau_terminal_sliding_evidence` (with `toolchain.txt`, `process/`, dummy files), two unlisted
  archives without `toolchain.txt`, `docs/ordinary_parent/`, `docs/earlier_run/` (holds `toolchain.txt`) and the symlink
  fixtures. The replica is deleted and rebuilt from scratch before every case and every lifecycle sequence, and shown equal
  to the first replica built for that version.
* `lean` and `lake` are shims (`WORKDIR/shims/`): every invocation is appended to the run's own shim log; `--version`
  prints a stub and exits 0; `lake build` exits 97. The verifier's PATH is the shim directory, the directory of the
  `python3` running the script, `/usr/bin`, `/bin` (asserted to hold no `lean`/`lake`). No real toolchain is ever started.
* Every case runs against BOTH scripts. ACCEPTED = exit 97, destination created holding `toolchain.txt`, shim log not
  empty. REFUSED = exit 2, the refusal on standard error (2 lines; 3 for an unset/empty `EVIDENCE`), empty shim log, and the
  replica's whole tree (names, types, sizes, link targets, file hashes) unchanged.
* Cases: g01-g13 of the Phase 1 brief (198 single cases, 9 lifecycle steps per version) and two informational cases (x08).
  The volume's letter-case behaviour is tested in the replica; the letter-case cases run only on a case-insensitive volume.
* Needs: python3 (3.13.12 was used), `/bin/sh`, git (status only). No Lean. Time: 35 s for 418 verifier runs on the
  development machine (2026-11-28).
* Log of record: `guard_controls_log.txt` (copy of `runs/guard_v1/guard_controls_log.txt`; results also in
  `runs/guard_v1/guard_controls_results.json`).

## `private_audit_controls.py` — the terminal-sliding audit validation (finding 2)

    python3 -I private_audit_controls.py WORKDIR --repo /Users/liamwelsh/Claude/turmite-lean \
        --under-test <repaired verify_parity.sh> --baseline <verify_parity.sh as committed at e14d1e05> \
        [--tracked-hashes <shasum list of the tracked files>] [--observe-only] [--skip-version-check]

* Builds the isolated copy `WORKDIR/iso/` from the repository's working tree by an explicit list: the tracked files under
  `TurmiteLean/` (the closed modules are copied unseen) and `scripts/`, `TurmiteLean.lean`, `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`, and the four `docs/*.txt` files read by `scripts/verify_preserved_milestones.py`
  (392 files at e14d1e05); checks every copy against the working tree (and, with `--tracked-hashes`, against that list);
  replaces the copy's `scripts/verify_parity.sh` by the script under test; gives the copy its build directory by
  `cp -cR <repo>/.lake/build iso/.lake/build` (a copy-on-write clone of Lake's build directory only: the rest of the
  repository's `.lake/` holds other milestones' work areas, including 795 entry names containing "report"); asserts no
  symlink, no `.git`, no evidence archive in the copy.
* Fixture states (Lean text inline in the script; it exists as a `.lean` file only inside `WORKDIR/iso/`; each state is made
  from the pristine copy and recorded as `WORKDIR/states/<state>.diff`):
  P+U (private + public theorem appended inside the namespace of `Terminal.lean`; `TurmiteLean/VrcFixture/Unrelated.lean`,
  imported by it, with a public theorem whose name lies in the stage namespace), N1 (an axiom in the unrelated module, used
  only by a private stage theorem), N1b (an axiom inside `Terminal.lean`), N2 (`terminal_sliding` renamed together with its
  own `#print axioms` line). The copy's fixture files are restored from `WORKDIR/pristine/` between states and at the end.
* Controls: P+U and N1 are FULL runs of the script under test in the copy (`EVIDENCE=docs/vrc_fixture_P_evidence` /
  `docs/vrc_fixture_N1_evidence`, `nice -n 19 sh iso/scripts/verify_parity.sh`); PRE runs the BASELINE's final check block
  (extracted byte for byte into `WORKDIR/blocks/`) on the P+U outputs; N3 (a)-(d) and M run the repaired block on DERIVED
  copies of the real P+U audit (`WORKDIR/derived/*_DERIVED_*`, each with `DERIVED_NOTE.txt`), and the baseline block on N3(b)
  and N3(d) with the private records removed, for the record; N1b and N2 run the verifier's own stage build (line 204) and
  inventory (line 210) command lines, then (N2) the repaired block against the P+U run's twelve other outputs plus the N2
  audit. P+U compares its outputs with the thirteen baseline outputs in `docs/m2_plateau_terminal_sliding_evidence/`.
* `--observe-only`: copy, checks, P+U state, stage build + inventory, print the fixture records exactly as Lean printed them,
  stop (used to fix the private-name pattern before the controls). `--skip-version-check`: omit `lake env lean --version`
  (the toolchain is still recorded by the verifier's `toolchain.txt`, compared byte for byte with the baseline).
* Needs: the repository with a current `.lake/build` (no `.lake/packages` exists at e14d1e05), the pinned toolchain
  `leanprover/lean4:v4.34.1` installed for elan (nothing is downloaded), python3, git (read only), `cp`, `diff`, `sh`.
  Lean and Lake run only inside the copy, one process at a time, under `nice -n 19`.
* Time on the development machine (2026-11-28): observation 15 s; full controls 449 s, of which the P+U full run 227 s and
  the N1 full run 208 s; the clone 0.4-0.5 s (2,688 files, 148,887,606 bytes apparent, blocks shared); Lake rebuilt nothing
  after the clone (pristine stage build 0.2 s, no "Built" line) and only the fixture modules in the full runs.
* Log of record: `private_audit_controls_log.txt` (copy of `runs/audit_v1/private_audit_controls_log.txt`); the observation:
  `runs/observe/private_audit_controls_log.txt`.

`runs/` holds the working directories of the runs of record (`guard_v1`, `observe`, `audit_v1`) with their console
captures beside them; the isolated copies there contain the repository's `.lean` sources, restored to pristine at the end
of each run. No fixture is stored as a `.lean` file in this directory.
