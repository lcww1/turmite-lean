# Proposed M3b messages — 20261016T192107Z

**PROPOSALS ONLY — M3a BLOCKED. Do not stage, commit, tag or push.** These messages are supplied for review and must not be used until the portability blocker is resolved, a new cold rehearsal passes and M3b is explicitly authorised. The current provisional manifest must then be regenerated.

## Proposed commit message

```text
Fix adjacent_box to use the closed STAR certificate

Replace the unintended auto-implicit STAR argument in the adjacent_box
example with GammaStarExamples.adjacent_star_positive, leaving only the
explicit interval index and its marking proof as theorem parameters.

Preserve the frozen v3 inventories and recognise only the documented
signature, proof-fingerprint and two-certificate dependency correction.
Retain the exact-signature and physical controls, strict foundation and
binder audits, UTF-8-compatible compatibility harness, accepted M2 PASS
evidence and unchanged earlier failed-attempt records.

Accepted M2 validation covers all 801 theorem/binder checks, 3,741 original
constants, 3,657 frozen foundation records, 41 main checks and 59 archived
commands. M3a archive readiness is recorded separately; this proposal
must not be used while cold-copy validation remains BLOCKED.
```

## Proposed annotated-tag name

`truchet-lean-v3.0.1-adjacent-box`

## Proposed annotated-tag message

```text
Truchet Lean v3.0.1 — adjacent_box maintenance correction

Baseline: truchet-lean-v3.0-D5a-D5b5b
Baseline commit: dbeaf12ec4b9ea21edd35af4c630466b9eb60022

Use the existing closed positive STAR certificate in adjacent_box.
Preserve the original A–C2, Phase II and Phase III inventories, with the
single approved example-signature correction documented explicitly.
Retain accepted M2 verification and the original failed-audit provenance.

Trusted foundations: propext, Classical.choice, Quot.sound.
Existing v1, v2 and v3 release tags remain unchanged.
```

The proposed messages do not assert a fresh M3a PASS. After the missing release-verification bootstrap/input is reviewed and successfully rehearsed, a new readiness statement and manifest must accompany any request to authorise M3b. No commit or tag has been created here.
