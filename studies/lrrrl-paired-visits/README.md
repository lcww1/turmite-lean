# The sharp joint cost of fifth and sixth visits

Start a fresh clockwise square with LRRRL at each corner, numbered 0 through 3 clockwise. An L changes internal status. An R preserves it. An interior departure forces the next visit at the following corner. After an exit any exterior entry is allowed. Start and finish outside. Require final counts 5kᵢ + 1 with kᵢ ≥ 0. Mark corners 0 and 2.

Let bᵢ(t) be 1 for an internal arrival and 0 for an exterior arrival. Sum over marked i and 1 ≤ j ≤ kᵢ. The first visit is excluded from both sums.

    H = Σ bᵢ(5j)          E = Σ (1 − bᵢ(5j+1))

Let Q count exterior R visits, called skips, on **all four** corners. The exact minimum over histories with the specified H and E is

    2(H+E) + 2                    if both are positive
    2(H+E) + 2 min(3,H+E)         otherwise.

This is PairLaw.sharp. The separate visit counts and crossing totals are free. With those data fixed the formula is a lower bound. A local witness need not extend to a global trajectory.

| Pair of arrival bits | H increment | E increment | H+E increment |
|---|---:|---:|---:|
| 00 | 0 | 1 | 1 |
| 01 | 0 | 0 | 0 |
| 10 | 1 | 1 | 2 |
| 11 | 1 | 0 | 1 |

For example H=E=2 costs ten skips. H=4, E=0 costs fourteen. The counts need not come from the same pair. The theorem concerns totals on two opposite corners, with no assumption of an immediate lap.

## Proof

Core.lean defines a history one visit at a time. Phase 5 is untouched. Once visited, the phase is the number of visits modulo five. The transition replaces it by the next residue. A pre-visit 4 therefore identifies every 5j and a pre-visit 0 identifies every 5j+1 after the first visit. The free-entry mode is 4. Other modes name the forced next corner.

For the lower bound store the two running counts capped at three. Give each step the cost change ΔQ − 2(ΔH+ΔE). The finite table stores a potential shifted up by one. The initial value is one, and every allowed transition raises the potential by at most the step cost. At the terminal phases the potential is at least one plus the correction in the displayed formula. Lower.lean proves the telescoping argument by induction on unrestricted histories. The cap applies only to the correction. The linear term uses the actual unbounded counts.

The generator supplies 33,391 rows. The kernel verifies the start, the bound at every terminal row, and the state, counters and inequality for every allowed successor. Nothing requires trusting the search or assuming it found all reachable states. Closure from the checked start suffices.

Sharp.lean checks the following families. A digit selects an exterior entry. Follow forced internal moves until exit. Exponents count repetitions, including zero.

| (H,E) | Exterior entry word |
|---|---|
| (0,0) | 02 |
| (0,1) | 00013100 |
| (0,2) | 1222222223322 |
| (1,0) | 10112211 |
| (2,0) | 0000320003333 |
| (h+1,e+1) | 000132 (013332)^h (022213)^e 22001 |
| (h+3,0) | 1122200032 (110123)^h 221133333 |
| (0,e+3) | 000000000 (022213)^e 1002233322 |

Each loop returns to the same phases and mode. One counter increases by one and the other stays fixed. The cost is two skips. Lean checks the expanded visits and proves concatenation and arbitrary repetition.

## Crossings and neighbours

Write F for internal first arrivals at the two marked corners. Let X and Y count their internal arrivals and departures, including R turns. Then

    X − Y = 2(H − E + F − 1).

Indeed, R contributes zero to X − Y. The first L contributes 2bᵢ(1) − 1, and the next two L visits in each pair contribute 2(bᵢ(5j) − (1 − bᵢ(5j+1))). This also gives the single-corner identity with constant −1 in place of −2 after expansion. Balance.lean checks the two-corner identity by telescoping a phase value of 0 at untouched, 2 at residue zero and 1 elsewhere. Given crossings and F, each additional internal fifth requires one additional exterior sixth.

Call a square active when at least one marked corner reaches visit five. Even at H=E=0 an active square requires at least two skips. The finite recursion safe checks that with at most one skip, no marked fifth can occur, and no such prefix can continue to depth 18. The base case at zero fuel returns false. Thus the check establishes exhaustion. PairLaw.charged gives Q ≥ 2(H+E)+2 on every active square.

On a shared marked corner, complementary arrivals supply exactly k internal fifths and k exterior sixths between the two squares. For k ≥ 1 both are active, so Q₁+Q₂ ≥ 4k+4. For r active squares with disjoint matched corner pairs of total multiplicity J, sum to get

    Σ Q ≥ 4J + 2r.

Unmatched corners can only add to the count. A chain with all contact multiplicities positive has J ≥ r−1, hence Σ Q ≥ 6r−4 for r ≥ 2. This improves the six-skip bound summed over r eligible squares when J > r. The general claim does not require every square to meet the hypotheses of that earlier theorem. The formal statements neighbors and patch take the arithmetic consequences of contact matching as hypotheses. Their geometric application is separate.

Run sh verify.sh with Lean 4.34.1 and Python 3.13. The replay regenerates the table in a fresh directory, compares it to the supplied certificate and runs the kernel checks. The axiom reports are in check.log.
