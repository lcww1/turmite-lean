// Scan complete discovery gaps. A segment ends at a north-facing origin return
// or at the next discovery. The opening and closing segments can be partial laps.
#include "alignment_walker.hpp"
#include <algorithm>
#include <iostream>
#include <string>

using Count = std::int64_t;
struct LineRanges {
    Count raw = 0, rawLo = 0, rawHi = 0;
    Count boundaryLo = 0, boundaryHi = 0, boundary = 0;
    Count positiveDrift = 0, negativeDrift = 0, maxMinority = 0;
    Count positive = 0, negative = 0;
    void read(bool forward) {
        if (forward) { ++positive; ++raw; } else { ++negative; --raw; }
        rawLo = std::min(rawLo,raw);
        rawHi = std::max(rawHi,raw);
    }
    void closeSegment() {
        const auto drift = raw-boundary;
        positiveDrift += std::max<Count>(0,drift);
        negativeDrift += std::max<Count>(0,-drift);
        maxMinority = std::max(maxMinority,std::min(positive,negative));
        boundary = raw;
        boundaryLo = std::min(boundaryLo,raw);
        boundaryHi = std::max(boundaryHi,raw);
        positive = negative = 0;
    }
};

struct Scan {
    Walker walker;
    std::vector<unsigned char> seen = std::vector<unsigned char>(Walker::width*Walker::width);
    std::vector<unsigned char> tape;
    Clock start = 0, shortGaps = 0, measured = 0;
    int startCell = Walker::origin;
    void finish() {
        check(tape.size() == walker.time-start, "gap clocks disagree");
        // R <= number of departures and s <= m.
        if (tape.size() <= 2ull*walker.area+1) { ++shortGaps; return; }
        ++measured;
        std::vector<LineRanges> lines(2*Walker::width);
        std::vector<int> touched, active;
        int cell = startCell;
        Count segments = 0;
        for (size_t j = 0; j < tape.size(); ++j) {
            auto d = tape[j];
            if (!seen[cell]) { seen[cell] = 1; touched.push_back(cell); }
            const int k = d%2 ? cell%Walker::width : Walker::width+cell/Walker::width;
            auto& line = lines[k];
            if (!line.positive && !line.negative) active.push_back(k);
            line.read(d<2);
            cell += walker.delta[d];
            if ((cell==Walker::origin && d==0) || j+1==tape.size()) {
                ++segments;
                for (int key : active) lines[key].closeSegment();
                active.clear();
            }
        }
        check(cell==walker.cell,"wrong gap endpoint");
        Count ranges=0, boundary=0, minority=0, unordered=0;
        for (const auto& line : lines) {
            ranges += line.rawHi-line.rawLo;
            boundary += line.boundaryHi-line.boundaryLo;
            minority += line.maxMinority;
            unordered += std::max(line.positiveDrift,line.negativeDrift);
        }
        check(boundary <= ranges && ranges <= boundary+2*minority && boundary<=unordered,
              "range certificate mismatch");
        check(minority<=Count(touched.size()),"lap capacity mismatch");
        std::cout << start << ',' << walker.time << ',' << walker.area << ',' << touched.size()
                  << ',' << segments << ',' << ranges << ',' << boundary << ',' << minority
                  << ',' << unordered << '\n';
        for (int c : touched) seen[c]=0;
    }

    void run(Clock end) {
        while (walker.time<end) {
            if (walker.board[walker.cell]==0) {
                if (walker.area) finish();
                walker.step();
                start=walker.time; startCell=walker.cell; tape.clear();
            } else {
                walker.step();
                tape.push_back(walker.heading);
            }
        }
        const bool fresh = walker.board[walker.cell]==0;
        if (walker.area && fresh) finish();
        std::cerr << "end=" << end << " area=" << walker.area << " final_fresh=" << fresh
                  << " short=" << shortGaps << " measured=" << measured << " unfinished="
                  << (fresh ? 0 : tape.size()) << '\n';
    }
};

int main(int argc,char** argv) {
    check(argc==2,"scan-lap-ranges END_CLOCK");
    std::cout << "opening,closing,area,sites,segments,range,boundary_range,max_minority,unordered_drift\n";
    Scan scan;
    scan.run(std::stoull(argv[1]));
}
