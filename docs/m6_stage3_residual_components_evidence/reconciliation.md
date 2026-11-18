# Reconciliation of the blind classification with the fixed statements and the sealed note

Working note of the Claude Opus 5.5 subagent (milestone m6-stage3-residual-components); not the report.

- Blind classification: `own_classification.md`, written before the sealed directory was listed; sha256
  378c463125a335341e884642a5a4a196c3abd0afcc5a8f5d72d5e89aa116d666, made read-only 2026-11-17 23:53:22 GMT.
- Sealed directory first listed 2026-11-17 23:53:33 GMT; `statements_s9.md` (sha256 77c8664d…f9d8508) and
  `sealed_note.md` (sha256 65901735…e873f5) read in full right after.
- Mechanical comparison: `reconcile.py` (asserts the three sha256 values; parses my components (section (d)), my
  V3 and corner cells (c), my condition table (g), my mirror map and inner components (f) and my verdict (i); extracts
  [D2]–[D11] from `statements_s9.md` by regex and evaluates them by a mechanical transliteration; parses the sealed
  note's N0 table). Run 2026-11-17 23:56:03, exit 0, output `reconcile.out`: **212 items, 212 agree, 0 differ.**

## What was compared, item by item (all AGREE)

1. Components: for each of the twelve anchors c of [D6], the half-edge SET of `loopHalfEdges c` [D2] equals the
   half-edge set of exactly one of my components C0–C11, `loopCells c` [D3] equals its cell set, and my
   representative lies in `loopHalfEdges c`; the matching is a bijection (anchors (1,1), (-1,1), (-1,-1), (1,-1),
   (2,0), (2,2), (0,2), (-2,2), (-2,0), (-2,-2), (0,-2), (2,-2) = my C0, C4, C7, C10, C1, C2, C3, C5, C6, C8, C9, C11).
2. Inner anchors [D4] = my four components sharing a cell with the origin component (C0, C4, C7, C10).
3. Mirror partners: `mirrorAnchor` [D7] agrees with my mirror map on all twelve; self-mirror: (2,0), (-2,0) = my
   C1, C6 (the two meeting the line).
4. V3 = the sixteen-cell block (my (c); the sealed note); corner cells [D8] = my four block corners, with the same
   adjacent side pairs ([D10] against my table (g) and my (c)).
5. [D9] even cells: each listed cell is a parity-0, non-ring cell of the matched component and appears among my
   offending cells for all-oddness.
6. [D10]/[D11]: my corner cell and its two sides for each of the eight corner components; corner-free anchors =
   my four corner-free components; every anchor in one of the two lists.
7. Statement shapes against my table: [S18] (meets the line iff c.2 = 0), [S19] (above iff 1 <= c.2), inner/outer
   against my visited and off-Gamma_3 columns, all-oddness failing at every anchor.
8. The sealed note's N0 table, row by row: cells, the even cell, visited, off Gamma_3, meets the line, above the
   line, corner (cell and sides) — all twelve rows agree with my table.
9. Verdict: mine B, the sealed note's B.

## Differences of presentation (not of substance)

- Representatives: mine are the first ring half-edges found (in `blankRing` order, sides N, E, S, W); the fixed
  statements use the anchor's south half-edge `⟨c, Side.south⟩`. Item 1 shows that the components are the same.
- My table lists every even/unvisited cell of a component; [D9] lists one per component (one of mine each time).

## Fixed statements beyond my classification

- [S14] (the count 12) and [S38] (no occurrence at the odd return 1) were not in my classification; the sealed note
  marks both as beyond the commission. By reading: [S38] holds because an odd cell at stage 1 is a core cell
  (`blankStage1` = 1 on the core, 0 elsewhere) and lies on the stage-1 origin curve (`visitCount_blankStage1`,
  `gammaCell_iff`), so (d) and the second conjunct of (a), both at p's own cell, are incompatible. It stays inside
  stages 0–3 and uses no lookahead conjunct.
- By reading, all 13 definitions and 38 statements agree with my classification and with the commission's target
  (a)–(e); [D12] is exactly the commission's conjunction for a general field and visited set, [D13] adds `r % 2 = 1`.
  No statement looked false; no settling scratch `example` was needed.

## Disclosure

The brief had already told me: the three module names (one, `AllLeftLoops.lean`, about the all-left configuration);
the commission's verdict options and its example "if every candidate already fails all-oddness"; the reviewed
stage-0–3 results. The docstring of `blankStage3` says every rotor is `left`. My classification was blind to the
statement texts, the anchor naming, the sealed table and the sealed verdict, not to these features.
