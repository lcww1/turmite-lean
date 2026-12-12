// Spatial ranges of phase-aligned pair completions on the recorded blank gaps.
// One slot along a line spans two lattice spacings. Width-w windows are indexed
// by their final slot. Each completion belongs to w windows, one per offset.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>

struct Range {
    int value=0, low=0, high=0;
    void add(int sign) {
        value+=sign;
        low=std::min(low,value);
        high=std::max(high,value);
    }
    int width() const { return high-low; }
};

struct Completion {
    int slot, sign, predecessor;
};

struct Gap {
    Clock opening, closing;
    int area, sites;
};

constexpr int slots = Walker::width/2;
using Line = std::vector<Completion>;

template<int width>
struct Bands {
    std::array<int,width> totals{};
    int independent=0;

    void add(const Line& events, int first, int last) {
        // Re-use the arrays one line at a time. Endpoints to the right of
        // the last eligible cell represent bands with empty trailing slots.
        std::array<int,slots+width> value, low, high;
        for (int j=first; j<last+width; ++j) value[j]=low[j]=high[j]=0;
        for (auto e : events) {
            for (int j=e.slot; j<e.slot+width; ++j) {
                value[j]+=e.sign;
                low[j]=std::min(low[j],value[j]);
                high[j]=std::max(high[j],value[j]);
            }
        }
        std::array<int,width> local{};
        for (int j=first; j<last+width; ++j) {
            // floor((slot + shift)/width) labels the bands.
            int shift = width-1-j%width;
            local[shift]+=high[j]-low[j];
        }
        for (int j=0; j<width; ++j) totals[j]+=local[j];
        independent+=*std::min_element(local.begin(),local.end());
    }
    void print() const {
        std::cout << ',' << independent;
        for (auto n : totals) std::cout << ',' << n;
    }
};

struct Audit {
    Walker w;
    // Bits record a departure during the gap and the pending pair's opening
    // direction and incoming heading. Clear only the sites actually used.
    std::vector<unsigned char> state=std::vector<unsigned char>(Walker::width*Walker::width);
    std::vector<Line> lines=std::vector<Line>(2*Walker::width);

    void measure(const Gap& gap, int expectedPairs, int expectedRange) {
        check(gap.opening>w.time && gap.closing>gap.opening &&
              gap.closing-gap.opening<std::numeric_limits<int>::max(), "bad gap clocks");
        w.runTo(gap.opening-1);
        check(!w.board[w.cell],"missing opening discovery");
        w.step();
        check(int(w.area)==gap.area,"opening area mismatch");
        std::vector<int> touched, active;
        while (w.time<gap.closing) {
            int c=w.cell;
            auto& old=state[c];
            if (!old) touched.push_back(c);
            int incoming=w.heading;
            bool opens=(w.board[c]&1)==0;
            w.step();
            int d=w.heading;
            if (opens) {
                old=32+4*incoming+d;
                continue;
            }
            if (old>=32 && (old&3)==d) {
                check(((old>>2)&3)==incoming,"two predecessors for a reinforcing pair");
                int k=d%2 ? c%Walker::width : Walker::width+c/Walker::width;
                int along=d%2 ? c/Walker::width : c%Walker::width;
                int predecessor=along+(incoming<2 ? -1 : 1);
                auto& line=lines[k];
                if (line.empty()) active.push_back(k);
                line.push_back({along/2,d<2 ? 1 : -1,predecessor/2});
            }
            old=16;
        }
        check(!w.board[w.cell] && int(w.area)==gap.area && int(touched.size())==gap.sites,
              "discovery gap mismatch");
        for (int c : touched) state[c]=0;

        Bands<16> groups16;
        Bands<32> groups32;
        int count=0, whole=0, sites=0, predecessors=0;
        std::array<Range,slots> atSite{}, atPredecessor{};
        for (int k : active) {
            Line& line=lines[k];
            int first=slots,last=0;
            Range raw;
            for (auto e : line) {
                raw.add(e.sign);
                atSite[e.slot].add(e.sign);
                atPredecessor[e.predecessor].add(e.sign);
                first=std::min(first,std::min(e.slot,e.predecessor));
                last=std::max(last,std::max(e.slot,e.predecessor));
            }
            for (int j=first; j<=last; ++j) {
                sites+=atSite[j].width();
                predecessors+=atPredecessor[j].width();
                atSite[j]=atPredecessor[j]={};
            }
            whole+=raw.width();
            count+=int(line.size());
            groups16.add(line,first,last);
            groups32.add(line,first,last);
            line.clear();
        }
        check(count==expectedPairs && whole==expectedRange,"pair census mismatch");
        check(whole<=predecessors && whole<=groups32.independent &&
              groups32.independent<=groups16.independent && groups16.independent<=sites,
              "range monotonicity");
        for (int j=0; j<32; ++j)
            check(groups32.totals[j]<=groups16.totals[j%16],"nested partition mismatch");
        std::cout << gap.opening << ',' << gap.area << ',' << gap.sites << ',' << whole << ','
                  << sites << ',' << predecessors;
        groups16.print();
        groups32.print();
        std::cout << '\n';
    }
};

int main(int argc, char** argv) {
    check(argc==3,"spatial-cancellation MEASURED_CSV BIAS_CSV");
    std::ifstream gaps(argv[1]), bias(argv[2]);
    std::string a,b;
    check(bool(std::getline(gaps,a)) && bool(std::getline(bias,b)), "missing table");
    std::cout << "opening,area,sites,C,site_ranges,predecessor_ranges";
    for (int width : {16,32}) {
        std::cout << ",line_min_" << width;
        for (int i=0; i<width; ++i) std::cout << ",w" << width << "_" << i;
    }
    std::cout << '\n';
    Audit audit;
    while (std::getline(gaps,a)) {
        check(bool(std::getline(bias,b)), "missing pair row");
        std::replace(a.begin(),a.end(),',',' ');
        std::replace(b.begin(),b.end(),',',' ');
        std::istringstream left(a),right(b);
        Gap gap{};
        check(bool(left >> gap.opening >> gap.closing >> gap.area >> gap.sites),"bad gap row");
        std::array<Clock,18> row{};
        for (auto& x : row) check(bool(right >> x),"bad pair row");
        check(row[0]==gap.opening,"unmatched clocks");
        audit.measure(gap,int(row[13]+row[14]),int(row[16]));
    }
    check(!std::getline(bias,b),"unused pair row");
}
