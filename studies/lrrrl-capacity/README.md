# Shared corners and the cost of a fifth arrival

**Liam Welsh · LRRRL · Shared-corner theorem · 1 January 2027 · Lean 4.34.1**

A square must use **one visit history for all its marked corners**. This yields a weighted inequality for any finite pattern of shared sites. For the LRRRL rule a second theorem gives the exact cost of supplying any number of internal arrivals at two opposite corners. Together the local bounds exclude the fourteen seven-block and six fourteen-block equality cycles left in the previous calculation.

## 1 · The shared-corner inequality

Choose a finite set of squares. A mark specifies a shared site, a visit index and a nonnegative integer weight. The two incident squares have complementary indicators for an internal arrival at that visit. For each square F let C(F) be an upper bound on the total weight it can receive internally in any one legal history, counting every incidence.

**Theorem.** If the histories are compatible, then

    Σ over marks m of w(m)  ≤  Σ over squares F of C(F).

Each mark contributes its weight exactly once. Regroup these contributions by square, then bound each square's contribution using its chosen history. This also works with unequal visit counts, repeated marks and zero weights. Rational weights can be handled by clearing a common denominator. If both incidences refer to the same square class, evaluate both on the same history. When using the list implementation, list each square class once for the sharpest bound.

**Lean.** Shared.capacity covers general nonnegative credits that meet each demand. Shared.weighted derives the weighted two-incidence inequality from the actual complement equations. Corners.patch specialises it to square profiles with a local upper certificate. A family with no legal history needs no maximum. The formulation using upper bounds handles it directly.

## 2 · A sharp law for two opposite corners

Start a fresh clockwise square and permit arbitrary exterior returns. Number the corners clockwise 0, 1, 2, 3. At each corner read LRRRL repeatedly. Right preserves internal or external status and left toggles it. An internal departure forces an immediate arrival at the next corner. After an external departure the next entry may occur at any corner. Assume all four visit counts end at 1 modulo 5.

A run starts with an external arrival and ends at the next external departure. Let G count runs using a clockwise edge. Each such run uses a given edge at most once. If eᵢ counts traversals of edge i → i+1, then Mᵢ = G − eᵢ counts the runs that miss it. Put **M = M₀ + M₂**. If Wᵢ counts completed groups of five visits at corner i, then G = 2 + Σ Wᵢ. Each nonempty traversal has two left turns.

Mark visits 5, 10, 15, … at corners 0 and 2. Count only arrivals along the corresponding incoming clockwise edge. H counts all such hits. B counts those followed by another multiple of five **at that same corner**, regardless of the arrival direction on that later visit. Equivalently, remove the last multiple at each corner before counting. A corner with no multiples contributes zero.

**Exact minima of M**, over all allowed local histories with the specified count, are as follows.

| Prescribed count | 0 | 1 | n ≥ 2 |
|---|---:|---:|---:|
| H = n, all hits | 2 | 6 | 2n + 4 |
| B = n, earlier hits | 2 | 6 | 2n + 6 |

If B is positive and M = 6, the only possible ordered splits (M₀,M₂) are **(1,5) and (5,1)**. Both occur. Thus (3,3) cannot supply even one earlier hit. The minima are global within the free-return model. A prescribed vector of visits and edge counts can raise them.

**Lean.** Corners.opposite proves the lower bounds for positive counts and the restriction on the split. Corners.sharp proves both exact minima for every natural number, including zero. Corners.exceptionalSharp gives the two directions of the exceptional case. Corners.earlyWord identifies the count stored in the proof with deleting the final multiple at each corner.

<!--demo-->

### What makes the bounds sharp

The digits below specify successive external entry corners. Each choice is followed through its forced internal steps. For n ≥ 2 insert the middle word exactly n − 2 times.

| Count | Start | Repeated word | End |
|---|---|---|---|
| H = n | 300021000222 | 00123123 | 23 |
| B = n | 112220003110122 | 311012 | 1303 |

Each repeated word restores the four phases and the information about the most recent multiples, adds one hit and increases M by two. Lean proves the effect of arbitrary repetition by induction. The entry list 02 gives the zero case. The list 0000113000000 attains one earlier hit with the split (1,5). Adding two modulo four to its digits gives the other split.

## 3 · The extra one-corner test

If corner 0 alone receives at least two internal hits on its multiples of five, then

    2M₀ + 2M₁ + M₂ + M₃ + W₁ ≥ 21 + W₀.

The constant 21 is attained. Corners.single and Corners.singleSharp check both claims. For example, the profile with visits (16,11,11,11) and edges (7,8,7,8) has misses (4,3,4,3). The left side is 23 and the required right side is 24. It can supply at most one hit at corner 0. The two-corner bound alone allows two.

## 4 · The twenty exclusions

For a (2,2)-translating tail, use complete histories far enough forward to avoid any prefix marks. In the coordinates of the previous strip model the two residue classes of a block have their side corners paired in opposite order. One of the identifications uses a translate by (2,2). The translation shifts physical times by one period and preserves visit indices. Across successive blocks the deep corner of one square meets the shallow corner of the opposite residue. At each meeting, the fixed arrival axis provides precisely the two complementary directions.

Rotate each charged endpoint to corner 0. A middle square must handle both corners 0 and 2. The original fourteen distinct capacity questions reduce to eleven up to rotation. For every one, Lean checks an upper bound **and** replays an attaining entry list. No common attaining history is assumed between squares.

| Cycle IDs | Example row sequence | Multiples per site | Available | Required |
|---|---|---:|---:|---:|
| 1, 6 | 448 or 451 | 3 | 0 + 4 | 6 |
| 3, 5 | 449 or 450 | 3 | 1 + 3 | 6 |
| 7, 10 | 173 → 378 → 216 | 3 | 1 + 3 + 1 | 6 |
| 8, 9 | 176 → 381 → 217 | 2 | 0 + 3 + 0 | 4 |
| 2, 4 | 253 → 257 → 379 → 217 | 2 | 1 + 1 + 3 + 0 | 6 |
| 11–20 | 347 or 355 | 2 | 1 + 2 | 4 |

For the previous witness, each of three shared sites requires one internal arrival on visit 5 and one on visit 10. The four capacities add to five. This fails already on the open sequence of four rows, independently of what happens across the closing join. Corners.previousWitness is the corresponding theorem.

**Lean.** Corners.allTwenty checks the supplied examples, their lengths, row overlaps including the closing join, absence of repeated row IDs within a cycle, the score identity for 816/7, and the edge reconstructions. It proves that no assignment of legal histories has complementary arrival prefixes on the indicated subpattern in any of them. Corners.sizes checks the split by cycle length. The prefix equations in Patterns.lean require the two arrival bits to add to one at each of the first k marked visits. They impose no matching on the suffix.

## 5 · How the certificates work

The finite state for the opposite-corner proof consists of four phases, a record of zero hits, one hit at 0, one at 2 or at least two hits, and two bits for the most recent multiples. There are 3,177 reachable states among the 10,000 possible codes. The three stored lower potentials concern

    M₀ + M₂ − 2H,    3M₀ + 4M₂,    4M₀ + 3M₂.

The first potential is stored with an offset of eight. At the end its unshifted value is at least four after any hit. It is at least six when there have been two or more hits and neither most recent multiple was internal. If a most recent multiple was internal, H ≥ B + 1 gives the extra two directly. For a single earlier hit at total cost six the last two potentials force the asymmetric split. The one-corner proof uses 1,059 reachable phase and capped-hit states and a separate potential for the expression in section 3 after subtracting W₀.

Python proposes the tables. Lean checks the initial entries, the inequalities on every represented transition, closure of represented states under all four external choices and the final inequalities. Induction proves them for paths of arbitrary length. The five-visit fuel limit per run is checked on reachable choices in Corners.terminates. No result depends on a Python optimiser finding an optimal table.

## 6 · Reproduction and scope

Use Lean 4.34.1 and Python 3.10 or newer. No external Lean library is required. Run from the extracted Capacity directory with Python assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
sh verify.sh
~~~

The script regenerates the tables, profiles, witnesses and row extracts in a temporary directory, compares the generated files and checks all 15 Lean modules. The alternative command `lake build` checks the supplied Lean sources directly. The printed axiom lists contain at most propext, Classical.choice and Quot.sound. Kernel reduction checks the finite certificates.

- **Incidence.lean** contains the general weighted theorem and uses only Std.
- **LocalModel.lean, Opposite.lean, Sharp.lean, Single.lean, Words.lean** develop the local model, sharp bounds and the link to ordered words. **Attained.lean** verifies the exceptional examples. **generate.py** builds the potential tables and their check.
- **Profile.lean, Profiles.lean, Patterns.lean, Rows.lean, Twenty.lean** give the local maxima, concrete patterns and their application. **cases.py** reads the previous row and cycle files in inputs. **coverage.json** lists cycle number, row sequence, initial residue or null for a side pair, k, capacities and rotated profile IDs.
- **mac.log** and **ryzen.log** record the clean checks. The browser example is an independent illustration of the entry lists.

The projection from a physical ant to the square model and the geometry of the strip remain mathematical assumptions of the application. The completeness of the supplied cycle list and the earlier potential calculation for the whole graph remain separate computational results. This package proves local obstructions. It does not establish the next exact graph optimum, settle highway existence or prove logarithmic confinement. Claude Code and Antigravity assisted with the review of incidence counting and translation assumptions.
