# Regression controls for the repairs of `scripts/verify_parity.sh` — final versions (Phase 2)

These are the Phase 2 copies of the Phase 1 scripts (`../regression/`), edited and then run against the placed script
(`verify_parity_repaired_v2.sh`, sha256 `c01c5d6543ecc687d1cf3a8600c22b6aa51c6e0f0da570bb448a459f8e532c8e`, 432 lines).
Each takes an EMPTY (or not yet existing) working directory as its first argument, writes only beneath it, prints a
table of expectations met / not met, writes its log there, and exits non-zero if any expectation is not met. None
changes the repository: they read it (file copies, `git -C <repo> ls-files`, and
`git -C <repo> --no-optional-locks status --porcelain` before and after, asserted equal). All run with `python3 -I`.

## `guard_controls.py` — the evidence-destination guard

    python3 -I guard_controls.py WORKDIR --repo /Users/liamwelsh/Claude/turmite-lean \
        --baseline <verify_parity.sh as committed at e14d1e05> --under-test <script under test>

* Replica of stand-ins rebuilt from scratch for every case (`WORKDIR/replica/`), shimmed `lean`/`lake`, both scripts run
  on every case, exactly as described in `../regression/README_regression.md`.
* Cases: g01–g13 as in Phase 1 (198 single cases, 9 lifecycle steps per version) and, new in Phase 2:
  g14-root / g14-child — a reserved name whose stand-in is REMOVED, in another letter case (Phase 1's informational x08):
  baseline A, repaired R, the refusal naming `docs/verification_path_check_evidence`;
  g15 — an existing reserved root in another letter case (`docs/PARITY_CERTIFICATE_EVIDENCE`): R → R, refused as existing
  by both, identical standard error;
  g16 — `docs/PARITY_CERTIFICATE_EVIDENCE_2`, a fresh name extending a reserved name in another letter case without a
  separator: A → A.
  g14 and g15 run only on a case-insensitive volume (tested in the replica; this volume is).
* Run of record (2026-11-28 14:12:12–14:12:43 UTC, 31 s): 422 verifier runs, 220 expectation rows met, 0 not met.
  Log of record: `guard_controls_log.txt` (copy of `runs/guard_v2/guard_controls_log.txt`).

## `compare_v1_v2.py` — v2 against v1 on the Phase 1 matrix

    python3 -I compare_v1_v2.py RESULTS_RUN1.json RESULTS_RUN2.json OUT_LOG --except x08u-root x08u-child

* Reads the recorded `guard_controls_results.json` of two guard runs and compares, per (case, version), the exit status,
  the complete standard error (each run's replica path replaced by `<REP>`), the shim-log length, snapshot equality and
  the entries created or vanished.
* Run of record: run 1 = `../regression/runs/guard_v1/guard_controls_results.json` (v1), run 2 =
  `runs/guard_v2/guard_controls_results.json` (v2): 414 pairs compared (207 script-under-test runs, 207 baseline runs), all
  equal; 0 different, 0 missing; new in run 2: g14-child, g14-root, g15, g16. Log of record: `compare_v1_v2_log.txt`.

## `private_audit_controls.py` — the terminal-sliding audit validation

    python3 -I private_audit_controls.py WORKDIR --repo /Users/liamwelsh/Claude/turmite-lean \
        --under-test <script under test> --baseline <verify_parity.sh as committed at e14d1e05> \
        [--tracked-hashes <shasum list>] [--observe-only] [--skip-version-check]

* Isolated copy, fixture states, controls P+U (full run), PRE, N3 (a)–(d), M, N1 (full run), N1b, N2, exactly as in
  `../regression/README_regression.md`; new in Phase 2: PA (stage level, after N2, against the P+U run's twelve other
  outputs): `private def vrc_fixture_private_def (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩` and
  `theorem vrc_fixture_public_def (n : Nat) : (vrc_fixture_private_def n).val = 0 := rfl` appended inside the namespace of
  the copy's `Terminal.lean`; every record that the baseline's 96 do not contain is printed exactly as Lean printed it;
  at least one must extend a private fixture name by a generated suffix, and the repaired final block must accept the
  audit. A second fixture (a private definition by pattern matching) is tried only if the first gives no such record.
* Run of record (2026-11-28 14:13:06–14:20:22 UTC, 435 s; `--skip-version-check`: the version was checked once in Phase 1):
  38 expectations met, 0 not met; P+U full run 209.0 s (PASS), N1 full run 205.3 s (exit 1, the V3 assertion); PA printed
  four new records — the public theorem, the private definition, and its generated `._proof_1` and `._proof_2` under the
  private name — and the repaired block accepted the 100-record audit (the second fixture was not needed). Log of record:
  `private_audit_controls_log.txt` (copy of `runs/audit_v2/private_audit_controls_log.txt`).
* Needs: the repository with a current `.lake/build`, the pinned toolchain installed for elan, python3, git (read only),
  `cp`, `diff`, `sh`. Lean and Lake run only inside the copy, one process at a time, under `nice -n 19`.

`runs/` holds the working directories of the runs of record (`guard_v2`, `audit_v2`), their console captures
(`guard_v2.console.txt`, `compare_v1_v2.console.txt`, `audit_v2.console.txt`; the private audit's exit status in
`audit_v2.exit_status.txt`, the guard's and the comparison's were printed by the launching command: 0 and 0), and the
scripts as used (`*.script_used.py.txt`). No script was edited after its run of record. No fixture is
stored as a `.lean` file in this directory; the isolated copy under `runs/audit_v2/iso/` holds the repository's sources,
restored to pristine at the end of the run.
