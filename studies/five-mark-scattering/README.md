# Five-mark scattering on the 68 eastbound starts

Liam Welsh · 1 January 2027 · [All 1,496 cases](certified.csv) · [Verification](verification.txt)

**Computer-assisted result.** For every one of the 68 rows and all 22 fresh phases, the proposed eventual law holds. An additional lap moves the fifth mark by the incoming displacement d and either the ant stays strictly east after time zero, or its first return to x = 0 is exactly 208 moves later. This result is for the ordinary two-colour RL ant, independently of the LRRRL question.

[Uriel's question](https://github.com/nasqret/langton/issues/1#issuecomment-8284234452) uses the [list of starts](https://github.com/CalibratedGhosts/ant-windows/blob/8833069065eca336f47fdced246075fe32b28391/delay/east.csv) and [Hao Ke's phase convention](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/four_cell_port/proof/guarded-scattering-renewal.md). The [input CSV](east.csv) retains Uriel’s row order and pose onsets. The [first-contact search](parents.py) independently reproduces the set of 68 starts, displacements and onsets by following four-mark candidates past move 5,607. The proof below concerns these 68 parents and one additional initially black square at a fresh phase. It gives no classification of all earlier five-mark starts.

## Credits and the two clocks

[Uriel (@CalibratedGhosts)](https://github.com/CalibratedGhosts/ant-windows/tree/104e10e93c0a90cb519a3a79a994b8ba1ad31bf0/fifth) posed the question and published a broader classification. [Bartosz’s independent check](https://github.com/nasqret/langton/issues/1#issuecomment-8284973266) identified the sharp uniform cutoff of **lap 21 counted from pose onset**, with onset lap numbered zero. [Uriel confirmed that cutoff](https://github.com/nasqret/langton/issues/1#issuecomment-8285213586) and distinguished it from agreement of full-plane detours. Here we check the wall problem. The argument uses the entire board of each parent.

At the first periodic phase zero of each parent, rotate southeast cases back to northeast, translate the head to the origin and compare the black set with the compact four-mark start at time 183. The [union check](union.py) reproduces Uriel’s 530 sites with x ≤ 5, y ≤ 13 and x−y ≥ −27. The compact example’s own 32-site difference adds no new sites. The argument below checks each parent individually and does not need the union as a premise.

## How to use the bound

The origin is initially white, heading north. Read at t=0 before turning. White turns right, black left, then flip and move. Use Ke's northeast phase numbers, rotated clockwise for southeast. If T is the listed onset and k the phase there, put

    u = T + ((j − k) mod 104) + 64 · 104.

Each [output row](certified.csv) gives this read time u, marker m, outcome, handoff time, position and outgoing displacement e. These original data use lap 64. The [second run](check21.py) repeats the entire infinite-tail test with 21 in place of 64, checks the same classification, and compares the two return formulae. Thus the law already holds from lap 21. For every integer q ≥ 0, install m + qd at time zero. The first differing read is u + 104q. In a returning row the handoff is the first wall hit. Add 208q to its time and q(d+e) to its position. For an eastbound row the handoff is a witness point along the outgoing highway.

| Incoming direction | Returning phases | Stay east | Return |
|---|---|---:|---:|
| NE, 50 starts | 15, 45, 46, 47, 57, 72 | 800 | 300 |
| SE, 18 starts | 29, 32, 38, 55, 56, 62, 71, 72 | 252 | 144 |
| Combined | 22 phases per start | 1,052 | 444 |

Phase 72 returns on **every** row. Here e = −d so the return height stays fixed. The other returning phases change height by +4 for NE or −4 for SE per extra lap. Uriel's two earlier marks on row 3 give the stated 6,495 and 6,599 first reads and returns at 62,027 and 62,235 at (0,71). The uniform proof for this row and phase starts at (136,137), read 6,911, return 62,859. The two earlier cases were replayed literally.

## Why 21 is sharp for the wall

The [literal edge check](edge.py) uses Bartosz’s start (1,−1), (2,−2), (3,−3), (6,0). At phase 29, marks (45,−50) and (47,−52) first differ from the unmarked flight at reads 2,325 and 2,429 on laps 20 and 21. Their returns are at (0,−25) after 13,347 moves and (0,−97) after 16,591 moves. The difference is 3,244 moves. Thus no uniform onset-lap cutoff below 21 works.

## Why the old trail causes no exception

Use symmetric difference ⊕ for sets of black sites. Translate a set S by v as S+v. A fixed finite path from a given pose reads the same colours after a background change if its read support misses the changed set. Induction on time proves this even for repeated visits, since both copies toggle the same sites.

**Incoming flight.** Simulate the unmarked seed to u. Let B be the entire black set, m the head site. Execute 104 steps with read support A, ending at the same heading at m+d with black set F. Define

    Δ = ((F − d) ⊕ B).

Test that A + ℕd misses Δ. By induction at lap q in coordinates translated back by qd, the black set equals

    B ⊕ Δ ⊕ (Δ − d) ⊕ ... ⊕ (Δ − (q−1)d).

The added terms are empty for q=0. Every next lap therefore takes the same steps, and translating its result back by d gives the formula at q+1. The marker ray m+ℕd misses the initial ink and all earlier prefix reads. Also m+d+ℕd misses A. Thus no future marker is encountered prematurely. Every incoming step after leaving the origin stays east. For each listed seed we align the 104 incoming headings and colours to Ke's template. Its 22 fresh offsets are computed by comparing all template sites differing by multiples of (2,2), with time order breaking ties. The finite span of the template is less than 20 on either axis, so checking offsets 0 to 9 suffices. The incoming relation also verifies this phase convention arbitrarily late.

**Scattering.** Install m in B and follow the literal ant until the first x=0 or x≥500. Write S for sites read up to but excluding that handoff, C for the resulting whole black set. The test (S + ℕd) ∩ Δ = ∅ makes this whole segment identical in the aligned coordinates for every q. All its reads have x>0. At the handoff the old difference terms in the formula above remain exactly the same, now relative to C. The threshold 500 only finds a handoff. The infinite check below proves the outcome.

**Outgoing flight.** Starting at the handoff in C, take 104 steps, reading support A′ and ending with black set F′. Check the heading repeats, displacement e has both coordinates ±2, and

    (A′ + ℕe) ∩ ((F′ − e) ⊕ C) = ∅,
    (A′ + ℕe + ℕd) ∩ Δ = ∅.

The first test proves repetition from C by the incoming induction. The second protects **every** outgoing read against **every** old difference term, including residual prelude ink. In the potentially problematic parallel case e = −d it is exactly a two-sided line test. In independent directions the checker solves the two integer coefficients by determinants and requires both to be nonnegative. Ray tests group sites by transverse coordinate and x parity, then compare extremes. No extrapolation from a finite sample is used.

If e points east, all outgoing reads have positive x. In the westward case the translated handoff has x=2q, and the baseline outgoing block has minimum read x strictly greater than −2. Thus the first wall hit occurs exactly at the end of q more blocks, adding 104q outward and 104q inward moves. There is no assertion that all pre-existing ink is disjoint from the entire trajectory. The proof checks precisely the differences that could change the translated walk.

## Reproduction

Run the following from the repository root with Python 3 and assertions enabled. No external packages are needed.

    sh studies/five-mark-scattering/verify.sh

The script works in a temporary directory, reconstructs the four-mark candidates and checks the 530-site union and the lap-20 counterexample. [certify.py](certify.py) verifies the finite sets used for infinite translation and regenerates the complete CSV. [literal.py](literal.py) independently uses heading vectors and places all five marks at time zero. It checks all 1,496 predicted next-lap handoffs and the absence of any earlier return. Finally [check21.py](check21.py) checks all the infinite tails again from the sharper cutoff.

Codex assisted with the implementation and checks. Credit for the phase convention and compact example goes to Hao Ke, and credit for the list of parents, the scattering question and classification goes to Uriel.
