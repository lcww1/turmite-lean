# Finite computations for section 5

Use a fresh copy of this directory, Python 3.10 or later, and a C++17 compiler. Keep assertions enabled. No external Python packages are needed.

```sh
set -e
cp Box.csv original-box.csv
cp Intervals.csv original-intervals.csv
c++ -O3 -std=c++17 Box.cpp -o box
./box > Box.csv
cmp Box.csv original-box.csv
python3 Check.py
python3 Run.py
cmp Intervals.csv original-intervals.csv
c++ -O3 -std=c++17 Walk.cpp -o walk
./walk | diff -u Walk.csv -
```

The two exhaustive counts in Box.cpp use directed paths and a disjoint-set representation of components. Their exponents must differ by a constant for each shape. Bounds.py evaluates these integer polynomials. Check.py uses interpolation to compare the smaller even boxes with Strip.py. Run.py evaluates the larger boxes separately with strict rational comparisons and rounds outwards at eleven decimal places. Walk.cpp uses independent redraw samples from three fixed pseudorandom seeds with rejection of the one surplus integer. The upper simulation stops if it exceeds the allocated array. Every upper move represents two physical moves for the purpose of locating completed laps. The final two columns describe the upper simulation, including any unfinished arc. Simulations have no role in deriving the bounds.
