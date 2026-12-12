// Replay the measured blank gaps, with lap zero the initial north-facing lap.
// Check parity on successive uses of each exit and track both parity streams.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

using Count = std::int64_t;
struct Range {
    Count value = 0, low = 0, high = 0;
    void add(Count delta) {
        value += delta;
        low = std::min(low, value);
        high = std::max(high, value);
    }
    Count width() const { return high - low; }
};

struct Line {
    Range physical, returns, alternating, alternatingReturns;
    Range steps[2], sampled[2];
    Count rises[2]{}, falls[2]{};
    Count positive = 0, negative = 0, minority = 0, exits = 0;
    Range pairs, tail;

    void pairStep(int sign, bool repeated) {
        pairs.add(repeated ? sign : 0);
        tail.add(repeated ? -sign : sign);
    }

    void read(int parity, int sign) {
        physical.add(sign);
        alternating.add(parity ? -sign : sign);
        steps[parity].add(sign);
        if (sign > 0) ++positive;
        else ++negative;
    }

    void close(int parity) {
        Count d = positive - negative;
        returns.add(d);
        alternatingReturns.add(parity ? -d : d);
        sampled[parity].add(d);
        rises[parity] += std::max<Count>(d, 0);
        falls[parity] += std::max<Count>(-d, 0);
        minority = std::max(minority, std::min(positive, negative));
        positive = negative = 0;
    }

    Count budget(int parity) const { return std::max(rises[parity], falls[parity]); }
    void verify() const {
        check(alternatingReturns.width() <= alternating.width() && alternating.width() <= exits,
              "parity width outside edge capacity");
        check(physical.width() <= 2*pairs.width()+tail.width(), "pair range bound");
        for (int p : {0, 1}) {
            check(physical.width() <= 2*steps[p].width() + alternating.width(), "physical bound");
            check(returns.width() <= 2*sampled[p].width() + alternatingReturns.width(), "return bound");
            check(sampled[p].width() <= budget(p), "one-parity count bound");
        }
    }
};

struct Gap {
    Clock start, end;
    Count area, sites, segments, range, boundary, minority, unordered;
};

struct Audit {
    Walker walker;
    // Low four bits mark exits already seen in the gap, high four their last lap parity.
    std::vector<unsigned char> used = std::vector<unsigned char>(Walker::width * Walker::width);

    // Store the lap and direction of a pending first read. Zero means no
    // pending read inside this interval. Absolute lap zero has code one.
    std::vector<Clock> pending = std::vector<Clock>(Walker::width * Walker::width);

    void measure(const Gap& row) {
        walker.runTo(row.start-1);
        check(walker.board[walker.cell]==0, "gap did not open at a discovery");
        walker.step();
        check(walker.area==row.area, "area mismatch");
        const auto openingLap = walker.laps;
        std::vector<Line> lines(2*Walker::width);
        std::vector<int> active, touched;
        Count pieces = 0, doubles = 0, cancelled = 0, adjacent = 0, delayed = 0;
        while (walker.time < row.end) {
            int cell = walker.cell;
            check(walker.board[cell]!=0, "early discovery");
            const Clock lap = walker.laps;
            int parity = lap%2;
            bool opens = (walker.board[cell]&1)==0;
            walker.step();
            int d = walker.heading;
            int key = d%2 ? cell%Walker::width : Walker::width + cell/Walker::width;
            auto& line = lines[key];
            if (!line.positive && !line.negative) active.push_back(key);
            int bit = 1 << d;
            auto& mask = used[cell];
            if (!mask) touched.push_back(cell);
            if (mask & bit) {
                check(bool(mask & (bit<<4)) != bool(parity), "edge reused on same parity");
            } else {
                mask |= bit;
                ++line.exits;
            }
            if (parity) mask |= bit<<4;
            else mask &= ~(bit<<4);
            bool repeated = false;
            if (opens) {
                check(!pending[cell], "pair opened twice");
                pending[cell] = 4*(lap+1)+d;
            } else if (pending[cell]) {
                Clock delay = lap+1-pending[cell]/4;
                int previous = pending[cell]%4;
                repeated = delay%2==1;
                check(d==(repeated ? previous : (previous+2)%4), "pair direction mismatch");
                if (delay==0) ++doubles;
                else if (!repeated) ++cancelled;
                else if (delay==1) ++adjacent;
                else ++delayed;
                pending[cell] = 0;
            }
            line.pairStep(d<2 ? 1 : -1, repeated);
            line.read(parity, d<2 ? 1 : -1);
            if (walker.home() || walker.time==row.end) {
                for (int k : active) lines[k].close(parity);
                ++pieces;
                active.clear();
            }
        }
        check(walker.board[walker.cell]==0, "closing discovery missing");
        check(Count(touched.size())==row.sites && pieces==row.segments, "partition mismatch");
        for (int c : touched) {
            used[c]=0;
            pending[c]=0;
        }
        Count pairRange=0, tailRange=0, absolutePairs=0;

        Count range=0, boundary=0, minority=0, unordered=0, edges=0, discrepancy=0, sampledDiscrepancy=0;
        Count physical[2]{}, sampled[2]{}, budgets[2]{};
        for (const auto& line : lines) {
            line.verify();
            pairRange += line.pairs.width();
            tailRange += line.tail.width();
            absolutePairs += std::abs(line.pairs.value);
            range += line.physical.width();
            boundary += line.returns.width();
            edges += line.exits;
            discrepancy += line.alternating.width();
            sampledDiscrepancy += line.alternatingReturns.width();
            minority += line.minority;
            unordered += std::max(line.rises[0]+line.rises[1], line.falls[0]+line.falls[1]);
            for (int p : {0,1}) {
                physical[p] += line.steps[p].width();
                sampled[p] += line.sampled[p].width();
                budgets[p] += line.budget(p);
            }
        }
        check(range==row.range && boundary==row.boundary && minority==row.minority &&
              unordered==row.unordered, "census mismatch");
        check(tailRange<=2*row.sites, "unpaired range exceeds site allowance");
        std::cout << row.start << ',' << openingLap << ',' << edges << ',' << discrepancy << ','
                  << sampledDiscrepancy << ',' << physical[0] << ',' << physical[1] << ','
                  << sampled[0] << ',' << sampled[1] << ',' << budgets[0] << ',' << budgets[1] << ','
                  << doubles << ',' << cancelled << ',' << adjacent << ',' << delayed << ','
                  << absolutePairs << ',' << pairRange << ',' << tailRange << '\n';
        if (row.start==24802372946 || row.start==312) {
            const auto& zero = lines[Walker::half];
            std::cerr << "opening=" << row.start << " column=0 E=" << zero.sampled[0].value
                      << " O=" << zero.sampled[1].value << " B=" << zero.returns.width()
                      << " A=" << zero.alternatingReturns.width() << " Be=" << zero.sampled[0].width()
                      << " Bo=" << zero.sampled[1].width() << '\n';
        }
    }
};

int main(int argc, char** argv) {
    check(argc==2, "measure-lap-bias MEASURED_CSV");
    std::ifstream file(argv[1]);
    std::string line;
    check(bool(std::getline(file,line)), "missing gap file");
    std::cout << "opening,lap,exits,alternating,alternating_returns,physical_even,physical_odd,"
                 "sampled_even,sampled_odd,budget_even,budget_odd,"
                 "doubles,cancelled,adjacent,delayed,absolute_pairs,pair_range,tail_range\n";
    Audit audit;
    while (std::getline(file,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream input(line);
        Gap row{};
        check(bool(input >> row.start >> row.end >> row.area >> row.sites >> row.segments >>
            row.range >> row.boundary >> row.minority >> row.unordered), "invalid row");
        check(row.start>audit.walker.time && row.end>row.start, "invalid chronology");
        audit.measure(row);
    }
}
