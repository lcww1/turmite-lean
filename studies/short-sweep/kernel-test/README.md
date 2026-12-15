# Can the Lean kernel check many right turns at once?

This experiment tests a faster route to certifying blank trajectories of the word L^(n−2)RL. The kernel evaluated a Boolean verifier on 163 proposed packets totalling 116,224 right turns, then `leanchecker` replayed the declarations. All 12 deliberately damaged packets gave false. [Run log](evidence/bench.log) · [Verifier](Packet.lean) · [Bitonic sort](Routing.lean) · [Independent audit](audit.py)

**Proof status.** Each kernel equality refers to the value of the Boolean verifier on a specific input. There is no Lean theorem connecting this verifier with the physical orbit yet. Packet composition and starting states were checked with a separate literal Python replay. These tests contribute zero lengths to the formal classification. The ordinary direct proofs in the accompanying study remain the reference.

## Reproduce

In a fresh copy use Lean 4.34.1, a C++17 compiler, Python 3 and the macOS time utility. Pass a checkout of [turmite-lean at 199f05b](https://github.com/lcww1/turmite-lean/tree/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd). On the research Mac run through the installed external-volume job launcher. The script takes about a minute locally and creates its own proposals, traces, modules and logs.

~~~sh
bash run.sh /path/to/turmite-lean
~~~

Case 13 begins from blank. The two other tests use independently proposed checkpoints after 6,881,280 right turns at n=49 and 714,636,160 at n=8. [cases.py](cases.py) generates the packet data, then [audit.py](audit.py) visits every physical cell in the test intervals, checking that the proposed start and finish data agree between packets and with the input. Coordinates in the logs have an offset. The n=13 replay from the origin facing north ended after 250,740 moves. A further 28 left turns reached the ledger observation at (34, −58) facing north with 3,119 nonzero cells.

| Length | New right turns | Physical moves | Packets | Build / replay, seconds | Module bytes |
|---:|---:|---:|---:|---:|---:|
| 13 | 17,920 | 250,740 | 35 × 512 | 1.19 / 1.39 | 458,400 |
| 49 | 32,768 | 1,625,331 | 64 × 512 | 1.56 / 1.85 | 835,208 |
| 8 | 65,536 | 525,736 | 64 × 1,024 | 2.60 / 3.35 | 1,621,480 |

Elapsed timings are from one loaded machine. They include reading each packet file and starting Lean. They exclude generating certificates, the Python cross-check, building the two common modules and any future proof of composition. A comparison with a complete orbit proof has to include those missing steps.

## Why these checks matter

For 7 ≤ n ≤ 64 write m = n−2. Store the distance to the next R at a cell in the range 0 through m+1. A virgin cell has distance m. Four left turns traverse a unit square and restore the heading. Use corner order NE, NW, SW, SE. The packet supplies the bottom-left address, winning corner, number q of complete left-turn laps and four distances before each right. All fields fit into one 64-bit slot. Large natural numbers give many independent slots, with spare bits for comparisons.

1. Start the square at corner d. If the winner is j, let k = (j−d) mod 4. Subtract q from each distance and one extra from the k corners before j in cyclic order. Reject any underflow or a proposed winner whose starting distance differs from q. This enforces the earliest occurrence of the first right, including ties. The winning distance is reset to m+1.
2. The right advances the square diagonally towards its winning corner. The new starting corner is j−1 modulo 4. Check the entire chain of positions and headings, including both endpoints. Guard the coordinate edges so the packed x and y fields cannot wrap into each other. Sum 4q + k + 1 physical moves per slot.
3. Form four records per right, ordered by site then time. Each holds the incoming and outgoing distance. Add two records per boundary site at times 0 and 65,535. Their outer fields carry the sentinel 128. Disjoint synthetic addresses pad short lists. In the generator every real site in a packet has a boundary pair.
4. Sort using fixed compare-and-swap layers on 64-bit slots. Each comparison uses bit 63 as a borrow guard. A packet passes only when consecutive distance fields agree, first and last are bounded by sentinels and the address cannot change within a chain. Thus the end value of each real visit must agree with the next read or the proposed output. The test accepts unused sites only with unchanged values. The separate literal audit checks uniqueness of supplied boundary addresses and tracks their state between packets.

[Negative controls](negative.py) change one field at a time, including a pose, elapsed time, square coordinate, proposed winner, lap count, old distance, boundary value, address and reserved bits. Their declarations assert rejection.

## Next proof obligations

Prove extraction and noninterference for the packed fields, then verify the comparator and sorting network. Relate one accepted square to the existing single-right transition, including the exact move count. Prove that an ordered chain of records is a valid partial map update and that boundary summaries compose without losing untouched cells. Finally connect a blank packet chain to the existing finite observation theorem. A path touching more than twice as many sites as rights needs extra boundary space or a fallback. The current generator detects this and stops.
