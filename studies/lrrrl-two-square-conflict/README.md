# Lean proof of the two-square obstruction

**Two contacts suffice to exclude the pair, even though every independent linear score on the 18 arrival equations fails to do so.**

Each square is fresh and clockwise, with LRRRL at each corner. At a corner i take n visits, incoming and outgoing crossing counts p and q, and ℓ = 2⌊n/5⌋+1 L turns. This formula for ℓ applies to the four counts here. The exterior L quota is a = (ℓ+q−p)/2. The interior L quota is ℓ−a. There are q−a interior R visits and n−ℓ−q+a exterior R visits.

Core.lean uses these quotas, numbered visits and a forced-next-corner field. A free step can enter anywhere. A step on an internal departure must visit the next corner. Completed histories finish outside with all quotas consumed. Corner indices and the internal pre-visit counts start at zero.

The two profiles are defined in Core.lean as fa and fb. The short contact uses A1 and B3 and the long contact uses A3 and B1. Use visit counts (6,7,11,11) and outgoing crossings (2,5,6,5) for A, then (6,11,11,7) and (5,6,5,2) for B. Let r count interior arrivals on visits 2–4 at the short contact. Let x and y indicate interior arrivals on visits 5 and 6 at the long contact. Encode the three quantities as r+4x+8y. A match would give a sum of 15.

The generator proposes sets of attainable suffix scores for 1,655 and 1,512 states. Lean checks coverage of the terminal case and every legal continuation. FaceA and FaceB prove containment in {2,10,13} and {1,10,14} respectively. These sets suffice for Conflict.lean to prove Pair.conflict. The separate visit enumeration also shows all six values occur.

Average.lean replays four explicit words as lists of individual corner visits. The first seven components count interior arrivals at the short contact, then eleven at the long contact. For each component the four words supply exactly two. Pair.meanIdentity and Pair.noLinearGap prove that independent maxima cannot fall short of the demand for any list of signed integer weights on the 18 comparisons. The explicit component identity gives the same conclusion for real weights by linearity.

The model is local. To rebuild from regenerated sources in a fresh temporary directory, run `sh verify.sh` in this directory.
