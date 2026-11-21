# Pinned sources and build provenance

| Component | Repository and revision | Version used |
|---|---|---|
| Proof library | `/Users/liamwelsh/Claude/turmite-lean` at `d16bdf037d935e47792cd69f7ad4be4d0413c998` | Parent `4e2dbd47e4f64951b95b35c5eab717982c34f1d5`, tree `c697e0b39273c5fa2cb447a97c99a11e8a14c640` |
| [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) | `076e8e57707e813375e8f9da8bf989799ace9680` | Tag `v4.34.0`, exporter metadata 3.1.0, NDJSON 3.1.0 |
| [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) | `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` | Cargo package 0.4.32, pinned lockfile |
| Lean and Lake | Lean commit `5045d0056413266e57c625dcd7c365b10e377c52`, installed arm64 release | Lean 4.34.1, Lake 5.0.0-src+5045d00 |
| Native build tools | Homebrew Rust 1.99.0, Cargo 1.99.0, Apple clang 21.0.0, Lean distribution clang 22.1.4 | [Version strings](tool-versions.txt) |

The reviewed commit adds the three stage-13 modules, imports, verification material and evidence. The previous paper audit's 25,825 bytes are an exact prefix of the revision, with 4,621 bytes appended. All 5,555 archived file contents matched the commit's Git blob identifiers. Every project `.olean` used here was compiled into the audit's separate `olean/` directory. [Commit changes](commit-changes.tsv) · [Archive verification](snapshot-validation.txt) · [Tree](tree) · [Snapshot file hashes](snapshot.sha256) · [Build product hashes](oleans.sha256)

The official exporter had a 4.34.0 tag and no 4.34.1 tag. Its unmodified source built with the task-local environment override `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1`. The export header identifies that exact Lean binary. Nanoda's parser accepts formats from 3.1.0 inclusive to 3.2.0 exclusive. Compatibility was demonstrated on controls, the pilot and the full export. Both upstream source trees remained unpatched. [Exporter format](../tools/lean4export/format_ndjson.md) · [Exporter implementation](../tools/lean4export/Export.lean) · [Nanoda parser](../tools/nanoda/src/parser.rs) · [Tool commands and hashes](binaries.sha256)

| Executable | SHA-256 |
|---|---|
| lean4export | `17da1e168bf5d41484c940e41c1f68230798ebb38d09174b564e955895279d0f` |
| nanoda_bin | `44ec7b3f2ff1af538c2da8bd3d86592995828dc396e7fecf69c786276b593968` |

## Reproduction

Use a fresh directory with the same layout, a newly extracted copy of [the Git archive](../snapshot.tar), the two pinned tool trees and the audit scripts. Regenerate path-bearing configurations for the new directory. The recorded JSON for each measured process includes its exact working directory, arguments, timeout, elapsed time and exit status. [Build and checker logs](../logs/) · [Bounded runner and environment](../scripts/run.py)

1. In the exporter checkout build with `lake --no-cache build` and the Lean override above. In the nanoda checkout use `cargo build --release --locked -j 2` with local Cargo home and target directories. Build `Export.Parse` with `lake --no-cache build Export.Parse` for the structural read-back.
2. Run the isolated controls. Create the pretty-printer destination files before the final checks. The valid theorem's mutated export and the forbidden-axiom fixture each have their own configuration. [Control inputs](../controls/) · [Configurations](../configs/)
3. Run `scripts/scope.py` and `scripts/build.py` with pinned Lean. The builder orders the unchanged files by imports and invokes `lean -j1 -R . -o OUTPUT SOURCE` in the snapshot, with only the newly built project directory in `LEAN_PATH`. It uses at most two concurrent compilers. [Module graph](../coverage/module-imports.json) · [Compiler log](../logs/project-build.stdout) · [Per-module diagnostics](../logs/modules/)
4. Run the inventory driver against the four module roots, then `scripts/select_roots.py`. For each stage `scripts/export.py` invokes the unmodified exporter with those imports, the argument separator and the complete explicit declaration list. Run `nanoda_bin CONFIG` on its output. [Pilot arguments](../coverage/pilot-roots.txt) · [Full arguments](../coverage/full-roots.txt) · [Full configuration](../configs/full.json)
5. Parse and compare the resulting declarations with `scripts/Compare.lean`. Rebuild the dependency indexes with `scripts/index_export.py`, then run the signature and inventory reconciliations. The timing guard reads the fresh run's UTC epoch in `manifests/start.epoch`. Check the SHA-256 manifests against the retained original bytes. [Audit scripts](../scripts/) · [Export hashes](exports.sha256) · [Configuration hashes](configs.sha256)

