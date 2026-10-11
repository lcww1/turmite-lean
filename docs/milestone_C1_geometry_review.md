# C1 preliminary geometry review

2026-10-11. Completed before C1 Lean implementation. **The convention is established: integer-coordinate extrema of the cells carrying internal arcs (Convention A).** Here “visited” means visited by the frozen curve, including blank cells, not the walker's history.

## Evidence and resolution

The read-only sources inspected are MECHANISM §§12gd D1, 12gj v2 §0/S1/S1′, 12gk, 12gl and 12gm P1/P3/P4; THEOREM Step 2; the referee3 blind derivation and corrected report; and all existing A/B1/B2 specifications and reports.

MECHANISM §12gd D1 (lines 17109–17112) defines cells(C) as the cells carrying an arc of C, including blank cells. §12gj §0 (17626) defines beta(s) as the bounding box of cells(s), empty for an empty segment. S1′ (17644–17646) includes only the F-cells whose new arcs the component traverses. §12gm P1(ii) (17857 onwards) decorates a port by the hull of its cell coordinate and its segment box. P4 explicitly warns that different reconstructed components can share F-cells. The corrected referee report §§2, 4(4), 6 supplies the same cell-support identity and empty-segment convention. The blind derivation's midpoint ports and extra internal-cycle term are superseded.

The executable reference definitions settle the coordinate convention precisely:

- `vant-hunts/results/theory/referee3/skel.py:40–47`: bbox returns `(min x, min y, max x, max y)` of integer cell coordinates; diameter is maximum span plus one.
- `referee3/halfedge.py:34–36`: an empty segment has an empty cell set and `box=None`; lines 50–53 form nonempty support by projecting actual arc identities to their cells.
- `referee3/halfedge.py:166–174`: the reconstructed box is the hull of segment boxes and singleton coordinate boxes of the particular new arcs traversed, compared against bbox of the actual full arc set.
- `results/theory/referee/truchet.py:83–89`: cells_of projects `(cell,corner)` arc identities; box_diam uses maximum coordinate span plus one.
- `results/theory/referee4/m4lib.py:90–96`: the subsequent P1 decoration uses the same singleton coordinate box, including when its segment is empty.

These files were read, not executed. No reference-tree output was generated.

The census calls its inclusive integer rectangle a “cell box” and measures its width as xmax−xmin+1. That terminology does not change the stored extrema to physical cell boundaries. Convention B, enclosing complete closed squares centred at the integer coordinates, would instead expand each nonempty coordinate box by one half in all directions. Convention C is the bbox of embedded quarter circles and requires a separate geometric proof. Neither is the literal bbox operation used in S1′ or its verification. There is no unresolved convention ambiguity for this milestone.

## Lean objects and proposed theorem

Existing integer cells, exact local pairings and residual/new connectivity represent every object needed. Introduce undirected internal-arc identities using the existing internal matching quotient; this retains the two arcs of a cell separately. Define curve support independently by the cells of arcs in its actual curve component. Define segment support by unchanged internal arcs in its existing residual component, excluding F. Define exchanged contributions by R-edges belonging to the skeleton component, then project to cell coordinates.

Introduce valid integer rectangles with `Option` for the empty rectangle, exact hull and finite support hull. No analytic embeddings, real arithmetic, floating point, Mathlib or dependency change is necessary.

For T, finite F and B1 termination h, let Gamma(C) be the value of B2's reconstruction bijection. Prove first the exact arc decomposition, then cell support equality, then

`box(Gamma(C)) = hull { beta(s) | S-edge(s) belongs to C } ∨ hull { singleton(cell(a)) | R-edge(a) belongs to C }`.

The affected support's finiteness is a consequence of finitely many terminated residual traces and finite F. It is not an extra hypothesis. Duplicate endpoint enumerations are harmless only after hull idempotence is proved. The theorem concerns arbitrary finite F, including disconnected sets and shared S/R edges.

## Incorrect alternatives and counterexamples

- An empty segment has no internal arc. Assigning it the origin box creates spurious extent for a translated adjacent-cell example away from the origin.
- For F consisting of the four cells around an all-L unit loop, switching the old tiling obtained by switching those cells in blank produces that loop with only empty segment contributions. Omitting its exchanged cells produces an empty box instead of its 2-by-2 inclusive cell box.
- In the existing separated example, the curves near (0,0) and (4,0) are distinct. Attaching all F-cells to the first extends its box to x=4 incorrectly.
- In the existing shared-edge example, the new blank arcs at (0,0) wrap NE and SW and lie on distinct unit loops. Identifying both arcs with the cell before assigning components merges distinct curves; the cell coordinate legitimately belongs to both supports.
- A single NE quarter circle in the cell centred at (0,0) has coordinate extrema x,y in [0,1/2], whereas its cell-centre box is the point (0,0), and its whole-cell box is [−1/2,1/2]². Thus the three conventions are not interchangeable, even at the level of one contribution. No continuous-curve equality is inferred from the result below.

The formal implementation will certify finite versions of the four combinatorial shortcut counterexamples. Continuous planarity, Jordan curves, containment requiring embeddings, origin/Born° identification, diameter-bin population identities, C2 join/split counts, interval factorisation and dynamics remain outside C1.
