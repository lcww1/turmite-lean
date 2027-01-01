# Twelve reads from every finite planar LRRRL start

Liam Welsh · 1 January 2027 · [Overlap argument](Overlap-proof.md) · [Verification](verification.txt)

**Theorem.** On the unbounded square lattice start one LRRRL ant in any pose, with all but finitely many sites at phase zero. Infinitely many distinct sites receive at least twelve reads each. This applies to escaping, translating and recurrent walks. It does not decide whether an LRRRL highway exists.

**Status.** This is a computer-assisted argument. The Lean 4.34.1 proofs use a projected model. They include the two checkerboards, recurrence argument, numerical table verification, boundary calculation, passage to unboundedly many sites and the deduction about actual period offsets. The projection of physical histories onto legal room records and the C++ enumeration of the table domains are hand and computational parts outside Lean. No claim of end-to-end verification from a raw simulator is intended.

## From five reads to twelve

[Josh Miller's proof](https://github.com/josh150/lrrrl-five-reads/blob/28d265528260ea2092ca2b55e0786ddf8e9dc49e/README.md#step-3-the-axis-of-arrival) supplies the missing five-read premise for permanent escape. A room is clean if it differs from the starting room and every corner starts fresh and receives at most four reads. With only LRRR available, a fresh corner is crossed at most once. A clean room's first passage uses consecutive clockwise corners because any earlier visit to another corner would already have involved this room. A second passage has just the two remaining corners. Its only possible turn in the opposite sense requires entry on the other axis. There is no third passage.

Colour the rotated square grid of clockwise rooms by coordinate sum modulo two. Moving to a neighbouring room changes this colour. Any clean passage turns a quarter turn, changing the arrival axis. The sum of these two bits modulo two is therefore invariant. After the path has left every room seen before the clean tail, both entries at a repeated room must be on the same axis, ruling out the opposite turn. Four successive turns return to exactly the same entry port, impossible at a good corner. The second cutoff is essential. An odd diagonal identification invalidates this room colouring. We use the theorem only on the plane.

There is a strengthening. Suppose only finitely many sites ever receive five reads. Every site visited infinitely often belongs to that finite set. If there is one, choose such a site with largest x+y. Eventually the north and east neighbours are never visited. The physical lattice checkerboard fixes the arrival axis at the site because axes alternate with site parity. Every sufficiently late arrival is therefore from the same direction, either from the west or from the south. Both L and R recur among infinitely many reads in every starting phase. Some such turn must send the ant north or east, a contradiction. Equivalently each recurrent site forces a recurrent north or east neighbour. The remaining case is precisely permanent escape, contradicted by Miller's argument under the same finite-five assumption. This argument uses escape only as an intermediate conclusion.

[The overlap proof](Overlap-proof.md), especially sections 2–6, then converts unbounded five-read counts to unbounded twelve-read counts, without needing periodicity. For F initially changed sites the finite-prefix estimate is

    H₅ ≤ [1970 (2F + 2H₁₂ + 2)]².

For a translating tail, each sufficiently late physical site gets one visit for each offset in its class modulo the actual displacement. Selecting a twelve-read site outside the transient yields twelve distinct offsets. No restriction on drift direction, speed, strip width or period is needed.

## What Lean checks

| Source | Role |
|---|---|
| [Miller.lean](Miller.lean) | Derives the arrival alternative from disjoint ports, proves the room-grid parity invariant, leaves the early rooms and obtains the four-turn contradiction. |
| [Common.lean](Common.lean) and [Tables.lean](Tables.lean) | Decode the finite records and prove the room, pair and individual score bounds by kernel reduction. |
| [Twelve.lean](Twelve.lean) | Sums by rooms and sites, bounds the shell contribution, proves the prefix estimate, the escape version and the projected strip version. |
| [Plane.lean](Plane.lean) | Derives physical arrival parity, proves a recurrent site forces another to the north or east, constructs the finite exceptional cover under a bounded fifth count, proves Twelve.planeTwelve. |
| [Tail.lean](Tail.lean) | Proves Twelve.translating from the positional shift and measured twelve-read lists. Distinct times at one site have distinct period offsets because the drift is nonzero. |

The precise projection hypotheses are visible in Physical, PlaneRun, Frame, Patch and Measured. Physical supplies actual moves, the LRRRL turn rule and per-site index updates. Lean proves recurrence of both letters at an infinitely visited site by tracking successive read indices. The index before reading p(t+1) includes any initial phase and the read at time zero. The counted field requires a site to appear on its fifth-read list after five further increments, which is conservative at the starting site. List sites in order of first reaching five. Each successive list extends the previous one. For an escaping walk enumerate the room entries at L crossings, which must be infinite since a final uninterrupted R run would stay in one room. Each room has finitely many entries. Outside the start, paint and heavy incidences, first arrival and unique port use give localRule. Measured names distinct sites and twelve distinct witness times, all available in the prefix history.

To construct Frame, mark the starting and current rooms and both incident rooms at changed or twelve-read sites. Outside distance six, each room survives the six pruning rounds of [project.cpp](project.cpp). For a pair with an endpoint farther than seven both adjacent cells lie beyond six, so both rooms have matching projections. Strip out the remaining boundary incidences as unmatched. Each lies at distance seven, so at most 224 per exceptional centre. At most 169 rooms per centre are discarded. Include sufficient empty padding or match zero ports with dummy empty rooms. Count the heavy columns and rows using changes of status on vertical and horizontal edges. Each occupied line needs two changes and each mixed room can cover at most two of either kind. The occupied rectangle product bounds the number of heavy sites. These facts supply Frame. Incidence is a permutation with multiplicities. No numerical score bound is supplied by Frame.

## Certificate and verification

[project.cpp](project.cpp) independently replays the [integer certificate](certificate.txt). It enumerates 2,420,695 histories under a cap of eleven and retains 449,429. A slot is one occurrence of a port in a room. Its key comprises the label, two circuit or idle flags and membership in selected partner sets and their neighbourhoods. These data determine the heavy bit and score. Four sorted keys per room yield 362,500 distinct room rows. Every actual pair has complementary labels and covers the other slot’s circuit flags and positive indices with the corresponding idle flags and negative indices. We allow all 11,909 pairs that meet these necessary conditions.

[generate.py](generate.py) projects each of the 4,578 keys to twice its score plus 16,066,108 plus its heavy bit. Every resulting natural number fits in eight decimal digits. Blocks contain 100 rows. The final pair block is padded with pairs of light slots of score zero. The proof only uses scores and heavy bits, so repeated projected rows do no harm. Replacing keys by these values preserves every actual incidence, including multiplicities.

The generated Lean modules supply these data to the kernel. It checks the score inequalities by reduction with `decide +kernel`. [Common.lean](Common.lean) proves that each successful block test transfers to every decoded row. The kernel checks the arithmetic on the supplied data. The proof that the data cover physical histories still uses the C++ enumeration and the hand projection above. No speed restriction is used. No Truchet reconstruction hypothesis is needed.

Run from the repository root with Lean 4.34.1, Python 3 and a C++17 compiler.

    sh studies/lrrrl-twelve-reads/verify.sh

The script regenerates the four text tables and the Lean data modules in a temporary directory. Compilation uses four workers by default. Set JOBS=1 to reduce peak memory. See the [verification record](verification.txt) for the exact counts and axioms. The room and pair inequalities themselves use only propositional extensionality and quotient soundness.

## Credits

[Josh Miller](https://github.com/josh150) supplied the five-read theorem and the room-colouring proof, including the reason odd diagonal tubes differ. His [reply](https://github.com/nasqret/langton/issues/1#issuecomment-8284205086) prompted the combination with the overlap bound. See also the earlier [six-skip theorem](../lrrrl-six-skips/). Codex assisted with the search, implementation and proof. Claude Code suggested the recurrent-site argument and Antigravity checked its role in the reduction to escape.
