# Alternative cell replay and discovery

The compact checker in the parent directory is sufficient. These files preserve the separate brute-force test. This version needs a C++17 compiler with OpenMP, at least 40 GiB of working space and substantial CPU time. Only use a new scratch directory. Copy this folder and the parent weight file while keeping their relative paths. Run the commands inside the scratch copy of Audit on a little-endian machine with 32-bit int.

    g++ -O3 -std=c++17 cap12.cpp -o generate
    ./generate </dev/null
    g++ -O3 -std=c++17 -fopenmp cycles.cpp -o cycles
    g++ -O3 -std=c++17 -fopenmp count.cpp -o count
    g++ -O3 -std=c++17 stream.cpp -o stream
    OMP_NUM_THREADS=5 ./cycles
    OMP_NUM_THREADS=6 ./count
    ./stream

The generator produces active. The cycle count before and after common ordering appears on the final line of cycles. The fourth number on that line counts the Cartesian products of the detailed choices before tail and run checks. The final line of count gives the ordered basic cycles, basic cycles with a completion, and admissible detailed tuples. Timings and intermediate parallel progress reports may differ. The file cells.bin has 35,625,788,880 bytes. Each consecutive group of four indices is one admissible cell. The order of chunks is immaterial. The stream test sums all four scores including multiplicities. It checks the final count and maximum. Only IDs used by the six-round library can appear. The search initially marked unused IDs with a sentinel. These were zeroed for the bundled file format and the entire stream was rechecked.

## Search

1. Sum the [pair charges](../pairs.txt) for each room to obtain its starting score. A trial projection to just sides separating heavy and light endpoints admitted a numerical balance. We therefore kept detailed interior sides too.
2. Give each detailed side a variable. For each room require the four variables plus the starting score to be nonnegative, with positive margin on mixed rooms. For every admissible cell require its four variables to sum to at most zero. Fix untouched sides to zero.
3. To reduce the search, subtract a provisional 990,000 from the starting scores of mixed rooms. For each side take the least resulting score among rooms using it. For a least score of at least 900,000, fix the side to minus the floor of a quarter of that least score. Otherwise try upper bounds of 215,000 below 300,000 and 80,000 above or at 300,000. This leaves 40,744,615 candidate tuples whose upper bounds sum to more than zero. These artificial restrictions are search choices only.
4. Repeatedly correct violated sums, splitting the correction across the four positions and respecting bounds. Use recently tight rows for several sweeps between full scans. With a target 500,000 on mixed rooms and zero speed and density terms, rounding left 69 small positive cell sums. Repair by bounded integral changes to side weights on near-tight constraints, with changes limited to 250 per side. Rows more than 1,000 away from equality cannot cross it. Finally ignore the search reductions and check every room and all 2,226,611,805 tuples with the fixed integers.

The search heuristic is not needed for reproduction. The saved certificate and both checking paths are supplied.
