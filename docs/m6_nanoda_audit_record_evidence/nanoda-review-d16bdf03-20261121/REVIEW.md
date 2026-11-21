# Review of the nanoda audit at d16bdf03

**Accepted: PASS for the complete stated mathematical scope.** No substantive coverage, axiom-policy, export-correspondence or proof-checking defect was found. This reviews the Codex chat “Audit turmite-lean with nanoda”, its follow-up about excluded helpers, and its retained evidence. The baseline is `d16bdf037d935e47792cd69f7ad4be4d0413c998`.

Original audit: [REPORT.md](../nanoda-20261121T101021Z-d16bdf03/REPORT.md).

## Checks reproduced in this review

- All 5,555 snapshot files match the exact commit's Git blobs. All 5,555 live tracked file hashes still match the audit's pre-run hashes. HEAD is the specified commit and tracked status is clean.
- Verified the report/delivery, tool binary, config, export, fresh `.olean`, snapshot and audit-material manifests. Both tool source checkouts remain clean at the recorded revisions.
- The four import roots cover all 312 canonical library sources. The retained fresh-build log accounts for every one with exit zero. I did not rebuild these modules again.
- Independently parsed the original full export: 18,350 declaration records, 2,161,318 expression records, no unsafe/partial declaration, no unresolved constant reference, and proof/definition bodies present. The raw declarations' names, kinds, type/body indices and line positions agree with the retained index.
- All 15,218 safe project declarations and all 9,967 project theorems are included. The only exported axioms are `propext`, `Classical.choice` and `Quot.sound`; hard-error enforcement is enabled and permit-all is disabled.
- Reproduced the standalone theorem-only closure output byte for byte: 17,561 declarations, zero unresolved dependencies and zero of the 93 partial helpers. Independently found zero references to any of those helpers anywhere in the full raw export, not just the theorem closure.
- Re-ran the valid, ill-typed-proof and forbidden-axiom controls, using copies of the original configurations that redirect output to this review directory. Results were respectively exit 0, the intended type-equality assertion rejection (101), and named forbidden-axiom rejection (1). The second is a diagnosed type-check failure in `check_declar`, not a generic crash counted as successful rejection.
- Re-ran nanoda on the complete unchanged export with two workers: **18,350 declarations checked, no errors**, exit 0, 12.023 seconds. No project source, export or original audit artifact was edited.
- Re-ran the structural read-back against the audit's fresh project objects and Lean 4.34.1: all 18,350 statements, available bodies, universes, declaration kinds, inductive families and recursor rules matched. The treatment of metadata and `letE.nonDep` agrees with the unchanged official exporter's documented erasure.
- Verified the stage-13 dependency facts: the window closure has 3,939 declarations and no declaration from the O1/exclusion module; the final exclusion closure has 3,949 and uses both the window and O1. O1 reaches the two reviewed visited-set theorems and all three literal-list membership facts.

Evidence: [review-results.json](review-results.json), [reproduced theorem closure](reproduced-theorem-closure.json), [checker/control reruns](reruns.json), [full checker output](full.stdout), [pinned read-back and final preservation](readback-pinned.json), [read-back output](readback-pinned.stdout). The scripts are [review.py](review.py) and [retry_readback.py](retry_readback.py).

## The 93 helpers do not make this a partial mathematical audit

They are individually inventoried compiler-generated partial definitions ending in `._unsafe_rec`. Their safe mathematical counterparts were exported and checked. Every project theorem is present, and neither the raw export nor its complete dependency graph references a helper. Thus they are not unverified premises of the checked theorems. Their compiled executable behavior, including its correspondence with the safe logical definitions, remains outside this audit.

The inventory reconciliation is consistent: 15,011 archived kernel records minus 93 partial helpers gives 14,918 checked inventory records; adding 299 private declarations and the unnamespaced `hello` yields 15,218 project records. A further 3,132 imported dependencies gives 18,350. The 6,602 named parity signatures are all covered; the parity kernel inventory's 11,354 rows include 85 of the excluded compiler helpers.

## Scope of the mathematical conclusion

The stage-13 theorem retains precisely its odd-return and visited-set premises:

```lean
¬ ∃ s : Nat,
    s % 2 = 1 ∧
    lapIter s blank = stage13Alternative ∧
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited
```

This independently checks the formal exclusion of this specific alternative as an odd blank return with that visited set. It does not prove determination on R, exclude every certified alternative, or supply a semantic review of all formal definitions. The independent checker, its supported kernel extensions, the permitted foundations, the source/export binding and the host implementation remain trust components.

## Process observations and review limits

One minor original-audit boundary deviation is visible in the chat: its first three read-only shell calls used `/Users/liamwelsh/Claude/Turmites` as the working directory, despite the commission's instruction not to execute anything there. They read the brief or list/search paths; they were not model runs or repository writes. The report's diagnostics note mentions initial reference-path inspection, but does not explicitly call out the working-directory restriction. This does not affect the mathematical PASS. No evidence reviewed suggests a new dynamical evaluation or research-source modification.

My first structural read-back attempt failed because `Lean.findSysroot` used the ambient `lean` command and found the machine's default 4.36.0 library. The original audit had correctly set `ELAN_TOOLCHAIN`. I corrected my own environment with explicit `ELAN_TOOLCHAIN`, `LEAN_SYSROOT` and toolchain `PATH`, preserved the failed log, and reran only the read-back. It then matched. This was a reviewer setup failure, not a nanoda or project disagreement.

I reproduced the checks above, read the audit scripts and relevant checker/exporter source, and inspected the audit chat. I did not independently rebuild the checker/exporter binaries, repeat the original fresh project build, replay every historical verification command, hash author-owned untracked files, or audit nanoda's implementation as a separate research project. The original audit's overall 14 min 49 s and 1.32 GiB nanoda peak / 2.23 GiB read-back peak are retained measurements; this review's reruns have their own timing logs.

The research checkout and all hashed original audit material remained unchanged after this review. No further full rerun is needed for this baseline on the evidence examined.
