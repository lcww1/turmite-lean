# Independent nanoda proof audit of turmite-lean

**PASS for the full mathematical scope at `d16bdf037d935e47792cd69f7ad4be4d0413c998`.** Nanoda checked 15,218 project declarations and 3,132 external dependencies, 18,350 declarations in total. These include all 9,967 project theorems, every one of the 8,975 named inventory entries, all 299 private project declarations, both opaque values in the export and the complete stage-13 exclusion proof. There were zero missing dependencies, skipped axioms or checker disagreements. [Full checker output](logs/full-check.stdout) · [Full coverage](coverage/full-summary.json) · [Pinned sources, tools and build commands](manifests/PINS.md)

The scope is every safe declaration owned by the 312 canonical library modules at this commit, including definitions, inductives, constructors, recursors and generated proof terms, plus their complete checking closures. The fresh environment also contains 93 compiler-generated partial definitions ending in `._unsafe_rec`. Nanoda cannot check these as logical declarations. All 93 are individually listed, and zero appear anywhere in the exported proof or definition closures. Their executable behavior remains unaudited. [Module import graph](coverage/module-imports.json) · [Project selection](coverage/full-roots.txt) · [93 compiler helpers](coverage/compiler-helpers.tsv) · [Declaration and dependency index](coverage/full-records.ndjson)

## Inventory reconciliation

| Pinned inventory | Named signatures checked | Archived kernel records | Independently checked records | Partial compiler helpers |
|---|---:|---:|---:|---:|
| Foundation | 738 | 1,552 | 1,546 | 6 |
| Phase 2 additions | 466 | 562 | 562 | 0 |
| Phase 3 additions | 1,169 | 1,543 | 1,541 | 2 |
| Parity, M6 and stage 13 | 6,602 | 11,354 | 11,269 | 85 |
| **Total** | **8,975** | **15,011** | **14,918** | **93** |

Module ownership added the 299 private declarations and the unnamespaced `hello` definition in `TurmiteLean.Basic` to the 14,918 checked inventory records. Import discovery required `Parity.All`, `Phase2.All`, `Phase3.All` and `Basic`. The foundational module `TurmiteLean` enters transitively. All 6,602 fresh parity signatures reproduced the archived file byte for byte. The Phase 3 comparison accounts for the reviewed postrelease change to `adjacent_box`. [Row-level reconciliation](coverage/inventory-reconciliation.tsv) · [Signature comparison](coverage/signature-reconciliation.json) · [Fresh statements and Lean axiom sets](coverage/source-statements.ndjson)

## Stage 13 and the pilot

The eight-root pilot passed. Its 5,622 declarations cover the actual-history bridge, stage-13 occurrence and zero forcing, chronological obstruction, return window, O1, exclusion and the conditional M6 composition `handoff_actual`. The window's dependency closure contains no declaration from the exclusion module. O1 uses the three reviewed list-membership proofs and the stage-9 and stage-13 visited-set theorems. Both O1 and the window occur in the final proof. [Eight exact signatures and dependency checks](coverage/PRINCIPAL.md) · [Pilot checker output](logs/pilot-check.stdout)

The principal theorem excludes precisely an odd blank return having both this field and this visited set.

```lean
¬ ∃ s : Nat,
    s % 2 = 1 ∧
    lapIter s blank = stage13Alternative ∧
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited
```

## Export integrity and foundations

Unpatched lean4export `076e8e57` produced NDJSON 3.1.0 under Lean 4.34.1. Nanoda 0.4.32 `0da9f98f` checked all declarations with two workers, 32 MiB stacks, Nat and String kernel extensions enabled, and a hard error for unpermitted axioms. The only axioms in either project export were `propext`, `Classical.choice` and `Quot.sound`. Their types and universe parameters matched the pinned Lean foundations. The four quotient primitives were checked as a package with their rules and the expected equality type. [Configuration](configs/full.json) · [Foundation source](manifests/foundation-source.txt) · [Axioms printed by nanoda](coverage/full-pretty.txt) · [Quotient checker](tools/nanoda/src/quot.rs)

The valid control passed. The ill-typed theorem and the forbidden axiom each failed at the intended check. A separate read-back compared every exported statement, body, inductive family and recursor rule against the fresh project objects and pinned foundations, accounting for the exporter's erasure of nonlogical annotations. The retained raw exports and indexes identify each declaration's type and body. [Control evidence](controls/RESULTS.md) · [Read-back result](logs/full-match-normalized.stdout) · [Per-root foundations](coverage/root-axioms.tsv) · [Failures, retries and reconciled differences](logs/NOTES.md)

## Resources and preservation

| Run | Export bytes | Export time | Nanoda time | Nanoda peak RSS | Nanoda exit |
|---|---:|---:|---:|---:|---:|
| Pilot | 29,416,568 | 1.64 s | 1.33 s | 146.44 MiB | 0 |
| Full | 125,055,562 | 4.60 s | 12.50 s | 1.32 GiB | 0 |

**Total elapsed 14 min 49 s** on the 16 GiB M2 MacBook Air, from 10:10:21 to 10:25:10 UTC on 21 November 2026. The largest recorded per-command peak RSS was **2.23 GiB** during the full structural read-back. The fresh project build took 148.97 s. Swap-outs stayed at 41,304. These are workload measurements from macOS `time -l`. [All timings and limits](manifests/timings.tsv) · [Build and export logs](logs/) · [Original exports](exports/) · [Export SHA-256](manifests/exports.sha256)

The live branch, HEAD, tracked status and SHA-256 values of all 5,555 tracked files matched before and after. All files in the pinned snapshot also passed final verification. Untracked author material was left alone. No task-owned checker remained running. [Before hashes](manifests/checkout-before.sha256) · [After hashes](manifests/checkout-after.sha256) · [Final ref](manifests/final-ref.txt) · [Process check](manifests/remaining-checkers.txt)

This result adds independent assurance about the exported formal proofs. It still relies on the source-to-export connection, the pinned Lean foundations, nanoda's implementation and the host runtime. The correspondence between the definitions and the intended mathematics, reachability questions beyond the stated theorem, and determination on R remain open to separate review.

