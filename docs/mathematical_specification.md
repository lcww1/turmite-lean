# Milestone A mathematical specification

## Authoritative sources and adopted convention

Read-only sources inspected on 2026-10-11:

* `../vant-hunts/MECHANISM.md`, §12gj, especially **0. Setting and notation (v2)**, Theorem S1, S2(i), and S4; §12gk records the correction. §12gl, mathematical review item 6, explicitly defines Q = S ∘ R and states the two-orbit correspondence. §12gm Theorem P1(i) repeats it and explicitly includes a shared-edge two-cycle.
* `../vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md`, §§1.1–1.5, §2 S1 and its Z-term remark, §5, and §6 attacks (1), (3), (7).
* `../vant-hunts/results/theory/referee3_report_2026-10-11.md`, §§2, 2.1, 4(7), 6 (corrected text), and 7.

The blind derivation uses midpoint ports and therefore has an extra internal-cycle term Z. It is an earlier convention, not the final specification. The report corrects it; §12gj's body incorporates v2 although its heading still says version 1. The v2 convention governs this formalisation.

An actual manuscript port is a **cell-side pair** (x,s), x in the finite exchanged-cell set F, s one of four sides. Two half-edges at the same geometric midpoint are distinct ports. Thus |P| = 4|F|. Delete the old arcs at F; S pairs the ends of each surviving segment **including empty segments** across adjacent F-cells. R pairs half-edges locally according to the new tiles, with no contraction through internal midpoints. There are 2|F| S-edges and 2|F| R-edges. Both matchings are fixed-point-free involutions. Empty segments carry no cells or bounding box, but their edges remain in S.

S never pairs ports from different lost components (blind derivation §1.4 and report §4(3)); mixing is through R. The segment extraction and the tile-table justification of these involution hypotheses are manuscript facts, not yet Lean theorems.

## Abstract finite combinatorial core

Milestone A abstracts the labelled half-edge set to a type P with an exhaustive finite list (`FinitePorts P`). This is ordinary finiteness; it imposes no geometric identification. A `PerfectMatching P` stores a map mate : P → P, involutivity, and absence of fixed points. The structural matching and orbit results will be proved for arbitrary P; finiteness is needed to close each component into a finite cycle.

An undirected matching edge is the unordered pair {p,mate(p)}. The alternating multigraph uses **tagged** S-edges and R-edges: even when S(p) = R(p), the two edges are distinct. Incidence counts edges, not distinct neighbouring vertices. Every vertex has one incident edge of each tag. Connectivity means reachability by a finite sequence of S- or R-steps. Components are the equivalence classes of that relation.

Q(p) = S(R(p)), first R and then S. Its inverse is R ∘ S. A Q-orbit is the equivalence class of the relation “the forward iterates of p and q meet”: ∃ m n : Nat, Q^m(p) = Q^n(q). This is equivalent to reachability by forward/backward Q steps. On finite P it is also equivalent to ∃ n, Q^n(p) = q. All equivalences will be proved explicitly.

## Statements fixed before implementation

1. **Matching:** mate(mate(p)) = p; mate(p) ≠ p; mate is bijective; mate(p) = q iff mate(q) = p.
2. **Multigraph degree:** for each p, the incident-edge type is in bijection with the two tags. In particular the S-edge and R-edge remain distinct when their endpoints coincide.
3. **Component normal form:** Connected(p,q) iff Orbit(p,q) or Orbit(S(p),q).
4. **Distinctness:** not Orbit(p,S(p)). Proof obligation, not an assumption. If Q^n(p) = S(p), reducing n by two and moving the basepoint to Q(p) eventually produces a fixed point of S (even n) or R (odd n). A common forward iterate reduces to one of these equations by cancelling the shorter power.
5. **Exchange:** S maps a Q-orbit bijectively onto another Q-orbit, squares to the identity on orbit classes, and fixes no orbit class. Algebraically S Q S = Q⁻¹. R exchanges the same two classes.
6. **Exactly two:** for each component through p, every contained orbit is either [p] or [S(p)], and these are distinct. Each component is in bijection with the unordered pair of these orbit classes. Unordered pairs are represented without choosing an orientation, by a quotient identifying an orbit with its S-image; equivalence with literal two-element membership is to be established.
7. **Finite alternating cycle:** each nonempty component has some ℓ ≥ 1 and distinct vertices u₀,…,u_{ℓ−1} in one Q-orbit, with Q(uᵢ) = u_{(i+1) mod ℓ}. Its vertices are exactly uᵢ and S(uᵢ), all distinct. S pairs uᵢ with S(uᵢ); R pairs uᵢ with S(u_{(i+1) mod ℓ}). This is a cycle of length 2ℓ with alternating tagged edges. For ℓ = 1 it is the two-vertex cycle with two parallel edges; Q has two singleton orbits.

The empty carrier has no components; a nonempty carrier with matchings needs no extra nonemptiness hypothesis beyond a chosen vertex. No planarity or cell geometry is needed for these combinatorial statements. Generic examples need not have |P| divisible by four; actual cell-side skeletons form a more restricted subclass.

## Correspondence and scope boundary

A1–A3 prove the abstract perfect-matching/2-regular alternating-cycle part of §12gj S1. A4 proves the permutation claim of §12gl item 6 (and §12gm P1(i)). They do **not** prove that an extracted skeleton's components equal the new tiling's Born° ⊔ {Γ}; that requires formal segment extraction and the frozen tiling. The cardinal slogan c(Q) = 2c(S ∪ R) follows from the two-class decomposition; the principal deliverable is the actual component/orbit-pair bijection.

The manuscript's displayed graph G = (P ∪ internal midpoints; …) retains wording from the midpoint construction even after P becomes half-edges. This project formalises the explicitly stated **port-level** multigraph S ∪ R on P, retaining empty S-edges, and makes no claim about a mixed half-edge/midpoint geometric graph.

The Born convention differs between sections: §12gj Born excludes Γ_{i+1}, whereas §12gg Born includes it. Use Born° for the excluded-origin population. The M = 0 branch has no skeleton cycle through the origin; c − 1 is used only for M ≥ 1 in the references. Neither population counts nor origin exclusion is part of A.

Box decorations, containment S5′, planarity, local tile switches, join/split counts, statistical laws and exponents are outside Milestone A. No work on Milestones B or C is authorised here.
