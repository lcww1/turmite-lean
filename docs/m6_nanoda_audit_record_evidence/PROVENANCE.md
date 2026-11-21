# Provenance index of this citation bundle

This directory is a citation bundle for [the nanoda audit record](../m6_nanoda_audit_record.md). It holds 54
byte-identical, unedited copies (172,072 bytes in all) of small files selected from the retained evidence of
the independent nanoda audit of turmite-lean at `d16bdf037d935e47792cd69f7ad4be4d0413c998` (41 files) and of
the review of that audit (13 files). It is a citation bundle, not a self-contained, rerunnable archive: it
contains no snapshot, build tree, tool checkout, binary or export, and the one script copied here,
`nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.py`, cannot run from here, since three of its inputs
(NDJSON files) were not copied. The two original directories remain the full evidence locations:

- original audit: `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03`
- review: `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121`

Each copy keeps its path relative to its original directory, under a subfolder named exactly like that
directory, so relative links between copied files keep working (for example, `REVIEW.md` links to
`../nanoda-20261121T101021Z-d16bdf03/REPORT.md`). The copies were made for the documentation commission of
2026-11-21 by a script that read each original and compared each pair byte for byte (in Python and with
`cmp`). The orchestrating session then placed the staged copies here unchanged and compared each placed copy
with its original again; it also added this sentence to this index, which a second script had generated. No
copied file was edited. `SHA256SUMS` lists the copies in `shasum -a 256` format, with paths relative to this
directory; this file is not listed. The audit's two hardware samples are not copied because they carry the
machine's host name; they are cited at their original absolute paths,
`/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/hardware-initial`
and
`/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/hardware-final`.

## Copies

| Path in this bundle | Original absolute path | Bytes | SHA-256 |
|---|---|---:|---|
| `nanoda-20261121T101021Z-d16bdf03/REPORT.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/REPORT.md` | 6,388 | `e43af9f62daf15d759bc6c069c99b8d7cf7880d4fe40dc1afb9e1f04af912228` |
| `nanoda-20261121T101021Z-d16bdf03/configs/full.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/configs/full.json` | 745 | `06b497c474ae44530f062d9f3c4a355cf061319a969cc05567fe7d80a97074fa` |
| `nanoda-20261121T101021Z-d16bdf03/controls/RESULTS.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/controls/RESULTS.md` | 2,237 | `3f41c9065807d40cb051448f1d03ee72d9ac25bd4fff385394cd408ff6ff1093` |
| `nanoda-20261121T101021Z-d16bdf03/controls/mutation.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/controls/mutation.txt` | 89 | `a541415ae59a4c29c94f2ce95978976f22bec958688593702f83e3ba46577097` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/PRINCIPAL.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/PRINCIPAL.md` | 3,189 | `91fa8cb51985b81c6cd30d5d4ad85ad58f5a1652c1a414100c6668defab971f9` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/compiler-helpers.tsv` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/compiler-helpers.tsv` | 8,866 | `f6a5b177c0295e567e411e7cb3270a641e3c027a373ff0e92ea82c45700632f9` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/full-pretty.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/full-pretty.txt` | 227 | `97359a6d7e29969a81228b208f5270afa6326f29138e4100c3bc760d8719dff9` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/full-selection.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/full-selection.txt` | 122 | `3b5d73540fc346359cf0d8f136983594ce6bdd8bfc1562a691c442c2ddded668` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/full-summary.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/full-summary.json` | 466 | `7bfc4a9d46635f0b89dfdec6dd0f17e21ce0bb09f05a253653cf212647f2dff7` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/import-roots.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/import-roots.txt` | 87 | `43795dbb67cd2b121b0adc8cbfe2c2efdf0942aaeed8a08d90b6ce1727b9b65a` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/inventory-summary.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/inventory-summary.json` | 895 | `54e6c7a56458c32c2af8ba3aaf6f0fca9e0a9af776cf5e3cb5fe517452c7a646` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/pilot-roots.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/pilot-roots.txt` | 380 | `6c9808e359e0fd6d9d3edd92b0d3d5490a5ed479d3796b7937b96a48bb68f2ce` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/pilot-summary.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/pilot-summary.json` | 2,139 | `5d11cebb3672398c5a030d54c7d664bc9ac5d68d611315d9542d6c1b58310a7d` |
| `nanoda-20261121T101021Z-d16bdf03/coverage/signature-reconciliation.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/coverage/signature-reconciliation.json` | 1,223 | `b8348e468266803ada028c76264524bef08de2910548850e8d46f76f37adcfc4` |
| `nanoda-20261121T101021Z-d16bdf03/logs/NOTES.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/NOTES.md` | 3,171 | `c307db8f88668d67c44f5021939fc1d70486f79673c0bb8f285cd2758a7d881c` |
| `nanoda-20261121T101021Z-d16bdf03/logs/diagnostic-corrected.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/diagnostic-corrected.stdout` | 100 | `6080b9064a01b0c6386f74e8d3363da649b8d470bc66b4d17ae64d218cf15339` |
| `nanoda-20261121T101021Z-d16bdf03/logs/forbidden-check-final.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/forbidden-check-final.stderr` | 107 | `eea6d10e625bd8b75bda7e322fa9844c996c9d7a3c62b57c2799db78721c165e` |
| `nanoda-20261121T101021Z-d16bdf03/logs/full-check.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/full-check.json` | 427 | `0a795e2dd2424aadb72e7a3c76f111851dbc6036193790181a9a4203972ccdb3` |
| `nanoda-20261121T101021Z-d16bdf03/logs/full-check.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/full-check.stdout` | 42 | `eb33e594e3ef56692d7149042553f5f3c3f813a683e587ae0e6508db6bb0f44c` |
| `nanoda-20261121T101021Z-d16bdf03/logs/full-match-normalized.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/full-match-normalized.stdout` | 172 | `68fee62583b8c9e3dc7bbfd8cc9af17807adf55db5153fa1d39f12dae80a3002` |
| `nanoda-20261121T101021Z-d16bdf03/logs/illtyped-check-trace.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/illtyped-check-trace.stderr` | 346 | `17379a14ddda0b23c345ff1bef4d0ce9b68745ccb4a468e06366c9a54a49b847` |
| `nanoda-20261121T101021Z-d16bdf03/logs/pilot-check.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/pilot-check.stdout` | 41 | `c6aaec111f660f6b522785337494417abbe3a7fff872375cf03e43143c45a59a` |
| `nanoda-20261121T101021Z-d16bdf03/logs/pilot-match.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/pilot-match.stderr` | 62 | `e94a93dd183e5215b8509cc4674d98a3117bdff8665dd8c0bcb95e43b7d28926` |
| `nanoda-20261121T101021Z-d16bdf03/logs/project-build.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/project-build.stdout` | 13,216 | `b7040bc0272d82c0b23c336510099285d87b9c2206ecc3db40154e215f6cf7d7` |
| `nanoda-20261121T101021Z-d16bdf03/logs/valid-check-ready.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/logs/valid-check-ready.stdout` | 38 | `0b6ea6996a0d03aa296eaaa81e6d3c3310f86e7ee603eb01a2c373f2e7e5a4c3` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md` | 4,706 | `6095984b1d05eb65065a89ab27c2e8d63146ec844eaf0a769fecb69453865f59` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/audit-material.sha256` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/audit-material.sha256` | 96,702 | `738b4888c8448c4c8ae0b23900dad543e89b87aba3a1e0c53de63606278534e2` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/baseline` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/baseline` | 219 | `02cbbbcf3148cc5a641c817a993c4851fdea3132e37f4f4e9f38cf4c55554156` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/binaries.sha256` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/binaries.sha256` | 683 | `22452ab82dba0b71c6c3158e27e88e9ba257453fc0d855fdf0cf822bf78bafba` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/configs.sha256` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/configs.sha256` | 735 | `833348252f7f551a9e5cf4c0759b1f988b46b3caf77cab95e53bd64f1139ef8f` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/delivery.sha256` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/delivery.sha256` | 802 | `1248aec38f98f3d642b4dfd30e18c876b333160e82b7de660700a46a46c7b7b8` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/exports.sha256` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/exports.sha256` | 444 | `7cae09aaaa209f6eb87de0d386787a908d4bc8abbaddd8f09d5a4ff4f6bb0919` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/final-ref.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/final-ref.txt` | 102 | `01aeaf2ff9c44b311d5d9f945f6b681653b3030b9604ebb178948c7c154a4564` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/finish.utc` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/finish.utc` | 21 | `b589b8f6702dd89b02e7b4baba187afd55c4fc34358f66ce2983b14309733b93` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/foundation-source.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/foundation-source.txt` | 721 | `fe21a8006840de7d1e304b79e712a141bde5b8379c58bb31a7361637d2b99980` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/snapshot-validation.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/snapshot-validation.txt` | 147 | `3e63e3042365291acfb23f6cad6cd1492f746075be7d06292d4016e538194b9a` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/start.utc` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/start.utc` | 21 | `83311a34c717a152f7b14f11f00d49eb473b339401d3cb047fe22c6404490fc0` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/timings.tsv` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/timings.tsv` | 2,940 | `22f6e68f73051c2ebb6551c07e02377542cb240e96602b3895f2915f82605fc0` |
| `nanoda-20261121T101021Z-d16bdf03/manifests/tool-versions.txt` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/manifests/tool-versions.txt` | 1,105 | `da053b146a3ad9329c0e57373df3d2d922d4a029e22ad7fc03d89164e43f85d5` |
| `nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.json` | 905 | `236023436bb00fc9d0be618b852e80e86032048edecde1a6e92b32c04d779a47` |
| `nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.py` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.py` | 4,031 | `2d8a77290c4d87e06a52e49554a75f23af8eaa28e5d39987e436f072a38849f0` |
| `nanoda-review-d16bdf03-20261121/REVIEW.md` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/REVIEW.md` | 6,971 | `5cba1d81c6fb5927b1d7c88d42317a5ca28583c55468c01cb1080f0c8471bc71` |
| `nanoda-review-d16bdf03-20261121/forbidden.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/forbidden.stderr` | 107 | `eea6d10e625bd8b75bda7e322fa9844c996c9d7a3c62b57c2799db78721c165e` |
| `nanoda-review-d16bdf03-20261121/full.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/full.json` | 735 | `2c466b25c980f690798b39a39bce4e65a61e61c9f42b1010e21483794cb7b895` |
| `nanoda-review-d16bdf03-20261121/full.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/full.stdout` | 42 | `eb33e594e3ef56692d7149042553f5f3c3f813a683e587ae0e6508db6bb0f44c` |
| `nanoda-review-d16bdf03-20261121/illtyped.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/illtyped.stderr` | 346 | `ea3805ffe16b7a6faab0889d729e2f420bb465af6b38a676ec836d9cb790276c` |
| `nanoda-review-d16bdf03-20261121/readback-pinned.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/readback-pinned.json` | 1,419 | `3421485a36de74fc3f54d40f3268ea8328acf782c311a38c5e9856096119bb87` |
| `nanoda-review-d16bdf03-20261121/readback-pinned.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/readback-pinned.stdout` | 172 | `68fee62583b8c9e3dc7bbfd8cc9af17807adf55db5153fa1d39f12dae80a3002` |
| `nanoda-review-d16bdf03-20261121/readback.stderr` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/readback.stderr` | 145 | `0f7027f4cd49dbdc89f61a1b9bf17801672b11f2c1364ae6f59b6e73fd1c77a1` |
| `nanoda-review-d16bdf03-20261121/reproduced-theorem-closure.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/reproduced-theorem-closure.json` | 905 | `236023436bb00fc9d0be618b852e80e86032048edecde1a6e92b32c04d779a47` |
| `nanoda-review-d16bdf03-20261121/reruns.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/reruns.json` | 272 | `f32b3a8dcb1be658059e54cae9767677fade572b281e0e9539f156c03a334fad` |
| `nanoda-review-d16bdf03-20261121/review-results.json` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/review-results.json` | 651 | `02b65bc0562d389ad361baddcd335977b3775531b745c37166186a7e76199cde` |
| `nanoda-review-d16bdf03-20261121/review.log` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/review.log` | 1,210 | `cab6b1edf5efda269aa5dc9333a6e21f1740e04989607c61a6764c53a8add106` |
| `nanoda-review-d16bdf03-20261121/valid.stdout` | `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121/valid.stdout` | 38 | `0b6ea6996a0d03aa296eaaa81e6d3c3310f86e7ee603eb01a2c373f2e7e5a4c3` |

## Hashes recorded by the audit's own manifests

The original audit recorded SHA-256 values in `manifests/delivery.sha256`, `manifests/audit-material.sha256`,
`manifests/configs.sha256` and `manifests/exports.sha256` (all four are copied here). For each copied audit
file that one of them lists, the SHA-256 of the original file was compared with the recorded value. Paths
below are relative to `nanoda-20261121T101021Z-d16bdf03/`.

- Equal to the value recorded in `manifests/delivery.sha256` (7 files): `REPORT.md`, `manifests/PINS.md`,
  `manifests/audit-material.sha256`, `manifests/binaries.sha256`, `manifests/configs.sha256`,
  `manifests/exports.sha256`, `manifests/timings.tsv`.
- Equal to the value recorded in `manifests/audit-material.sha256` (23 files): `controls/RESULTS.md`,
  `controls/mutation.txt`, `coverage/PRINCIPAL.md`, `coverage/compiler-helpers.tsv`,
  `coverage/full-pretty.txt`, `coverage/full-selection.txt`, `coverage/full-summary.json`,
  `coverage/import-roots.txt`, `coverage/inventory-summary.json`, `coverage/pilot-roots.txt`,
  `coverage/pilot-summary.json`, `coverage/signature-reconciliation.json`, `logs/NOTES.md`,
  `logs/diagnostic-corrected.stdout`, `logs/forbidden-check-final.stderr`, `logs/full-check.json`,
  `logs/full-check.stdout`, `logs/full-match-normalized.stdout`, `logs/illtyped-check-trace.stderr`,
  `logs/pilot-check.stdout`, `logs/pilot-match.stderr`, `logs/project-build.stdout`,
  `logs/valid-check-ready.stdout`.
- Equal to the value recorded in `manifests/configs.sha256` (1 file): `configs/full.json`.
- `manifests/exports.sha256` lists none of the copied files.
- No recorded value differs from the SHA-256 of its original file.
- Listed in none of the four (10 files): `manifests/baseline`, `manifests/delivery.sha256`,
  `manifests/final-ref.txt`, `manifests/finish.utc`, `manifests/foundation-source.txt`,
  `manifests/snapshot-validation.txt`, `manifests/start.utc`, `manifests/tool-versions.txt`,
  `theorem_only_closure.json`, `theorem_only_closure.py`. The two `theorem_only_closure` files postdate the
  manifests: their modification times are 12:20:24 (`.py`) and 12:20:29 (`.json`) UTC on 2026-11-21, against
  10:25:10 (`delivery.sha256`), 10:24:22 (`audit-material.sha256`), 10:24:22 (`configs.sha256`), 10:24:22
  (`exports.sha256`) UTC for the manifests.

The review directory has no hash manifest of its own. Copies with identical bytes:

- `nanoda-20261121T101021Z-d16bdf03/logs/forbidden-check-final.stderr` and
  `nanoda-review-d16bdf03-20261121/forbidden.stderr`.
- `nanoda-20261121T101021Z-d16bdf03/logs/full-check.stdout` and `nanoda-review-d16bdf03-20261121/full.stdout`.
- `nanoda-20261121T101021Z-d16bdf03/logs/full-match-normalized.stdout` and
  `nanoda-review-d16bdf03-20261121/readback-pinned.stdout`.
- `nanoda-20261121T101021Z-d16bdf03/logs/valid-check-ready.stdout` and
  `nanoda-review-d16bdf03-20261121/valid.stdout`.
- `nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.json` and
  `nanoda-review-d16bdf03-20261121/reproduced-theorem-closure.json`.
- `nanoda-review-d16bdf03-20261121/illtyped.stderr` and
  `nanoda-20261121T101021Z-d16bdf03/logs/illtyped-check-trace.stderr` differ only in line 2, the numeric
  identifier of the panicking thread.

## Links inside the copied documents

The copied Markdown files were not rewritten. Their relative links, found by script, fall into two groups.

Links that resolve within this bundle:

- `nanoda-20261121T101021Z-d16bdf03/REPORT.md`: `logs/full-check.stdout`, `coverage/full-summary.json`,
  `manifests/PINS.md`, `coverage/compiler-helpers.tsv`, `coverage/signature-reconciliation.json`,
  `coverage/PRINCIPAL.md`, `logs/pilot-check.stdout`, `configs/full.json`, `manifests/foundation-source.txt`,
  `coverage/full-pretty.txt`, `controls/RESULTS.md`, `logs/full-match-normalized.stdout`, `logs/NOTES.md`,
  `manifests/timings.tsv`, `manifests/exports.sha256`, `manifests/final-ref.txt`; and the directory `logs/`,
  present here only as a selection.
- `nanoda-20261121T101021Z-d16bdf03/controls/RESULTS.md`: `../logs/valid-check-ready.stdout`,
  `../logs/illtyped-check-trace.stderr`, `../logs/forbidden-check-final.stderr`.
- `nanoda-20261121T101021Z-d16bdf03/coverage/PRINCIPAL.md`: `pilot-roots.txt`, `pilot-summary.json`.
- `nanoda-20261121T101021Z-d16bdf03/logs/NOTES.md`: `../controls/RESULTS.md`, `pilot-match.stderr`,
  `diagnostic-corrected.stdout`, `full-match-normalized.stdout`, `../coverage/signature-reconciliation.json`,
  `../manifests/timings.tsv`.
- `nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md`: `tool-versions.txt`, `snapshot-validation.txt`,
  `binaries.sha256`, `../logs/project-build.stdout`, `../coverage/pilot-roots.txt`, `../configs/full.json`,
  `exports.sha256`, `configs.sha256`; and the directories `../logs/`, `../controls/`, `../configs/`, present
  here only as a selection.
- `nanoda-review-d16bdf03-20261121/REVIEW.md`: `../nanoda-20261121T101021Z-d16bdf03/REPORT.md`,
  `review-results.json`, `reproduced-theorem-closure.json`, `reruns.json`, `full.stdout`,
  `readback-pinned.json`, `readback-pinned.stdout`.

Links that need the original directories (the target is not in this bundle):

- `nanoda-20261121T101021Z-d16bdf03/REPORT.md`: `coverage/module-imports.json` (not selected, 45,647 bytes);
  `coverage/full-roots.txt` (over 100 KB, 685,253 bytes); `coverage/full-records.ndjson` (NDJSON, excluded);
  `coverage/inventory-reconciliation.tsv` (over 100 KB, 1,143,952 bytes); `coverage/source-statements.ndjson`
  (NDJSON, excluded); `tools/nanoda/src/quot.rs` (in a pinned tool checkout); `coverage/root-axioms.tsv` (over
  100 KB, 1,028,065 bytes); `exports/` (directory, not copied); `manifests/checkout-before.sha256` (over 100
  KB, 773,002 bytes); `manifests/checkout-after.sha256` (over 100 KB, 773,002 bytes);
  `manifests/remaining-checkers.txt` (not selected, 0 bytes).
- `nanoda-20261121T101021Z-d16bdf03/controls/RESULTS.md`: `valid.ndjson` (NDJSON, excluded); `illtyped.ndjson`
  (NDJSON, excluded); `../scripts/illtyped.py` (not selected, 489 bytes); `forbidden.ndjson` (NDJSON,
  excluded); `Unpermitted.lean` (Lean source, excluded); `../tools/nanoda/src/tc.rs` (in a pinned tool
  checkout); `../tools/nanoda/src/main.rs` (in a pinned tool checkout); `../configs/first-control/valid.json`
  (not selected, 546 bytes); `../logs/valid-check.stdout` (not selected, 110 bytes);
  `../logs/valid-check-final.stderr` (not selected, 160 bytes).
- `nanoda-20261121T101021Z-d16bdf03/coverage/PRINCIPAL.md`: `pilot-reviewed-signatures.txt` (not selected,
  8,243 bytes); `pilot-pretty.txt` (not selected, 8,796 bytes); `pilot-records.ndjson` (NDJSON, excluded);
  `../snapshot/docs/m6_stage13_reachability_exclusion_evidence/brief_statements.txt` (in the audit's snapshot
  of the audited commit; the same file is tracked in this repository as
  `docs/m6_stage13_reachability_exclusion_evidence/brief_statements.txt`, with identical SHA-256);
  `StatementConformance.lean` (Lean source, excluded); `../logs/reviewed-conformance.json` (not selected, 558
  bytes); `../logs/pilot-match-normalized.stdout` (not selected, 171 bytes).
- `nanoda-20261121T101021Z-d16bdf03/logs/NOTES.md`: `full-export.json` (not selected, 392 bytes);
  `../scripts/Compare.lean` (Lean source, excluded);
  `../snapshot/docs/postrelease_adjacent_box_M3a_20261016T192107Z_evidence/approved_mathematical_delta.json`
  (in the audit's snapshot of the audited commit; the same file is tracked in this repository as
  `docs/postrelease_adjacent_box_M3a_20261016T192107Z_evidence/approved_mathematical_delta.json`, with
  identical SHA-256); `../coverage/axiom-closure-comparison.tsv` (not selected, 1,527 bytes);
  `../coverage/package-axiom-paths.ndjson` (NDJSON, excluded); `foundations-reconcile.stdout` (not selected,
  120 bytes); `../manifests/hardware-initial` (names the host, excluded); `../manifests/hardware-final` (names
  the host, excluded).
- `nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md`: `commit-changes.tsv` (not selected, 7,611 bytes);
  `tree` (over 100 KB, 700,787 bytes); `snapshot.sha256` (over 100 KB, 773,002 bytes); `oleans.sha256` (not
  selected, 35,083 bytes); `../tools/lean4export/format_ndjson.md` (in a pinned tool checkout);
  `../tools/lean4export/Export.lean` (in a pinned tool checkout); `../tools/nanoda/src/parser.rs` (in a pinned
  tool checkout); `../snapshot.tar` (the audit's Git archive of the audited commit, 525,793,280 bytes);
  `../scripts/run.py` (not selected, 3,104 bytes); `../coverage/module-imports.json` (not selected, 45,647
  bytes); `../logs/modules/` (directory, not copied); `../coverage/full-roots.txt` (over 100 KB, 685,253
  bytes); `../scripts/` (directory, not copied).
- `nanoda-review-d16bdf03-20261121/REVIEW.md`: `review.py` (not selected, 10,634 bytes); `retry_readback.py`
  (not selected, 1,985 bytes).

External links, not checked: `nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md` to
<https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680>;
`nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md` to
<https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929>.
