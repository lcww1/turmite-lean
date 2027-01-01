# The optimal sixth-visit weight for three clockwise LRRRL squares

For the local histories below, **doubling one sixth visit gives a maximum score of nine against a demand of ten**. Among nonnegative linear weights on the nine specified comparisons this is the unique optimum up to scaling. This extends the [fixed-profile obstruction](../lrrrl-score-obstructions/) to unbounded visit counts with explicit local caps. It does not decide highway existence or a growth rate.

## The nine comparisons

Number visits from one at each corner. Score a comparison by adding one point for each of its two corners whose arrival has the indicated type. Thus a comparison can supply zero, one or two. Complementary arrivals require one point on every comparison.

| Positions | Contact | Visits | Arrival | Weights |
|---|---|---|---|---|
| 1–3 | F2 and G0 | 2, 3, 4 | interior | 1, 1, 1 |
| 4–5 | F2 and G0 | 6, 11 | exterior | **2**, 1 |
| 6–7 | G1 and H3 | 6, 11 | exterior | 1, 1 |
| 8–9 | G3 and H1 | 6, 11 | exterior | 1, 1 |

Independent histories may score nine with all weights one. The key restriction is that G can supply six points only by missing its exterior arrival on visit six at G0. This makes the fourth comparison decisive.

The [kernel-checked bound](Ten.lean) and [optimality theorem](Individual.lean) quantify over independent histories subject to the local conditions below. Lean uses natural weights. The argument extends directly to nonnegative real weights. Normalise the weights to sum to one and let δ be a guaranteed deficit. Nine examples each miss just one comparison, so every weight is at least δ. A tenth misses comparison 4 and supplies two on comparison 7, with one everywhere else. Thus weight 4 is at least weight 7 plus δ. Summing gives 10δ ≤ 1. Equality forces the displayed weights divided by ten. The bound attains that margin.

## Hypotheses

Number each square clockwise from 0. Every corner starts fresh with LRRRL. An L switches between exterior and interior and an R preserves that status. An interior departure forces the next corner immediately. After any exit the next exterior entry may be anywhere. Begin and end outside. Every terminal count is 5k+1 with k ≥ 2. The counts can differ between corners and there is no upper bound.

Write uᵢ for the number of exterior R arrivals at corner i. A positive excursion is a run from exterior entry to exit which crosses at least one interior edge. Write dᵢ for the number of positive excursions missing the directed edge i → i+1. These are componentwise upper bounds.

| Role | u | d |
|---|---|---|
| F | (0,1,6,1) | (3,4,5,2) |
| G | (3,4,1,4) | (3,6,5,4) |
| H | (0,5,6,5) | (5,6,7,4) |

For the old three profiles the visit vectors are (11,11,16,11), (16,16,11,16), (11,16,16,16) respectively. The crossing vectors are (8,7,6,9), (10,7,8,9), (8,7,6,9). They attain these u and d caps. The general statement does not assume these vectors or their uniform shifts.

## Proof of the unweighted bound

Let N be the number of positive excursions, eᵢ the number of crossings of edge i and nᵢ = 5kᵢ+1 the visits. Each positive excursion uses at most four edges, as checked within the caps. Each used edge is crossed once per excursion. Thus eᵢ = N−dᵢ. At corner i each L contributes one incidence to incoming plus outgoing crossings. Each interior R contributes two. There are 2kᵢ+1 left turns and 3kᵢ−uᵢ interior right turns, so

    8kᵢ + 1 + dᵢ₋₁ + dᵢ = 2N + 2uᵢ.

The certified local search proves F scores zero and H scores at most three. If H scores three then d₀−d₂ < 3. G scores at most five except that six is possible only with u₁ = 4, u₃ = 2 and d = (3,2,5,4).

For the exceptional G, subtract the incidence identities at 1 and 3. This gives k₁−k₃ = 1, hence n₁−n₃ = 5. Meanwhile e₀−e₂ = 2. The only side equations used are

    e₀(G) + e₂(H) = n₁(G)
    e₂(G) + e₀(H) = n₃(G).

Subtracting forces e₂(H)−e₀(H) = 3, or d₀(H)−d₂(H) = 3. This excludes score three for H. Hence G and H together score at most eight. Matching all three contacts demands nine. The Lean proof needs only the sum of the three early central comparisons and the sum of the two exterior comparisons at each contact, along with the two side equations.

## Proof without the side equations

The weighted checks impose no relations between histories. Write C for all five central contributions and D for the four side contributions. The first certificate gives 2C+D ≤ 13. Independent histories realise (4,5) and (5,3). With weights p,q and uniform deficit δ those witnesses imply δ ≤ p−q and δ ≤ q. Hence 3δ ≤ p+q and equality requires p = 2q.

The sharper certificate gives G's score plus its own exterior arrival indicator at G0 on the sixth visit at most six. F's score is zero, so its corresponding indicator is zero. H contributes at most three. Thus the unweighted sum plus this one comparison is at most nine. The total demand would be ten. The nonnegative integer weight theorem and explicit witnesses establish optimality among all nine separate weights. The same inequalities prove the real-weight statement directly by summation.

## How the finite check covers unbounded counts

For each corner store the exact pre-visit count through ten. From eleven onward store 11 + ((t−11) mod 5). This preserves the next turn, the next stored count, all scored events and terminal eligibility. The u and d counters are monotone, so a prefix exceeding any cap cannot return. Every admissible terminal history starts from the zero row and stays inside the caps.

| Role | Exterior states | Terminal states | Maximum unweighted score |
|---|---:|---:|---:|
| F | 1,203 | 2 | 0 |
| G | 35,209 | 33 | 6 |
| H | 93,107 | 96 | 3 |

The weighted tables reuse the 35,209 G states. For each row the kernel checks four possible entries. It follows each forced visit until exit or a cap violation. Exhausting the five-visit allowance fails the check, so the run length restriction follows from the certificate. At exit the destination must have the right counters and a price at least the old price plus the earned points. Terminal rows obey the claimed inequalities. Induction on the actual individual visits then bounds every admissible history, including ones visiting a table row repeatedly.

Core, Proof, Extra and ExtraProof implement the checks and induction. Balance proves the incidence accounting for prefixes and finished histories. Closing proves the unweighted result. Weighted, Examples and Sharp give the two-group result. Cards, Individual and Ten prove the nine-weight result with ten explicit triples. Digits in the Lean witness lists refer to individual visits, including forced visits. The generated tables are data checked by Lean. The generator is outside the trusted proof.

## Repeatable local examples

For each old profile, independently add 5p to every visit count and 4p to every crossing count. This preserves u and d. For G, u₁ = u₃ excludes the exceptional score six. The individual maxima remain 0, 5 and 3 for every p ≥ 0. Here is a direct way to attain them. Each digit specifies an exterior entry, with all forced visits understood.

| Role | Prefix | Loop | Suffix | Repetitions |
|---|---|---|---|---|
| F | 01322221023310223 | 1023 | 1022312323 | p−2 |
| G | 0111212333200010003103 | 3210 | 1322333 | p−1 |
| H | 01111111222222333130333120 | 3120 | 2322333 | p−1 |

The file families.py supplies the smaller base cases and replays each prefix, one loop and the completion. After each prefix all counts are at least eleven. A loop advances each corner by five visits and each edge by four crossings. It restores the phases without changing u, d or the score. Induction gives arbitrary repetitions. These are independent local examples. The shifts need not preserve any inter-square matching equations.

## Replay

Run `sh verify.sh` here to regenerate the tables, compare sources, replay the examples and build in a fresh directory. The reuse option allows cached Lake modules. The tables option stops before Lean. The exploratory script frontier.py collects possible nine-bit contributions at each state, then discards masks contained in another mask for the same role. This last step is valid for nonnegative weights. The script and the repeatable examples are separate executable checks.

The initial kernel builds ran in stages. The combined Lake build passed all 76 jobs. A subsequent replay regenerated the tables in a temporary directory, compared all 74 Lean files and reused the checked Lake modules. The file check.log records this replay and the axiom reports.
