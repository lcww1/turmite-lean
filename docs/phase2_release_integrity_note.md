# Phase II release integrity exception — D1–D4b

The user authorised this single documentation correction on 2026-10-13: remove exactly the final LF byte from `docs/phase2_D4b_report.md` so that the release passes Git's strict whitespace gate. No mathematical source, theorem statement, manuscript, historical verification script or frozen inventory is changed.

| Version | Bytes | SHA-256 |
|---|---:|---|
| Original accepted D4b report | 101405 | `7ba3155b2dff042c460b098f002555624c5305edd1e8fd905817583cea19e07f` |
| Corrected release report | 101404 | `656cd5758d8374fcef0b4ae3b6d6c1a1165285af9f5185e639001d24c8969618` |

The original ends with two LF bytes. The release retains its first 101404 bytes and removes only byte 101405 (`0a`). The original final text and all earlier line endings remain identical. This correction changes no mathematics or reported verification result.

The exact original bytes are retained reversibly in [the accepted report encoding](phase2_release_evidence/accepted_phase2_D4b_report.md.base64). Standard-library `base64.decodebytes` reconstructs the historical report; its SHA-256 must match the original hash above. Encoding avoids adding another copy with the same rejected blank line at EOF.

[The exception record](phase2_release_evidence/release_preservation_exception.json) and [pre-release hashes](phase2_release_evidence/pre_release_manifest.json) identify the operation and evidence. Original D0–D4b hash records, signatures, dependency inventories, checkpoint outputs and the closure preflight manifest remain unchanged. The portable closure auditor recognises only this exact report/hash/byte exception and verifies both the original encoding and the corrected bytes. No other accepted-file mismatch is permitted.

[Fresh release evidence](phase2_release_evidence/) records complete live and cache-free relocated mathematical audits, source preservation and whitespace checks. The new archive preparation report and staging manifest replace their earlier blocked proposal; exact prior versions and closure control records are retained under `phase2_release_evidence`. Historical closure reports and failed whitespace evidence describe the earlier preparation and are not silently rewritten.

The existing A–C2 tag, its 106 files, all 738 archived signatures and all 1552 archived kernel records must be preserved. The release audit checks the accepted 466 Phase II declarations and 2114 combined dependency records, including all D3 entries and physical examples. The permitted foundations remain `propext`, `Classical.choice` and `Quot.sound`.

The user also authorised retention of all historical evidence, including duplicated outputs. Git archival actions are conditional on every release integrity and verification gate passing. The final commit and annotated tag identity are reported after creation rather than embedded in their own committed payload. No push or D5 work is authorised.
