// Certify a uniform bound for every subinterval between blank LLRR discoveries.
// scan-cut-ranges END_CLOCK > long-gaps.csv
#include "alignment_walker.hpp"
#include <algorithm>
#include <iostream>
#include <string>

using Signed = std::int64_t;
constexpr int width = Walker::width;

static int lineIndex(int cell, unsigned d) {
    return d % 2 ? cell % width : width + cell / width;
}

// Direct fallback for small gaps on which the range certificate spends too much.
// Every run starts with empty slots, then extends its right endpoint one step at a time.
static Signed maximumSurplus(int start, const std::vector<std::uint8_t>& directions) {
    std::vector<int> cells;
    int cell = start;
    const std::array<int,4> delta{width,1,-width,-1};
    for (auto d : directions) {
        cells.push_back(cell);
        cell += delta[d];
    }
    auto sites = cells;
    std::sort(sites.begin(), sites.end());
    sites.erase(std::unique(sites.begin(),sites.end()),sites.end());
    std::vector<int> ids;
    for (int c : cells)
        ids.push_back(std::lower_bound(sites.begin(),sites.end(),c)-sites.begin());
    Signed maximum = 0;
    for (size_t i = 0; i < cells.size(); ++i) {
        std::vector<std::uint8_t> slots(sites.size());
        std::array<Signed,2*width> net{};
        Signed total = 0;
        for (size_t j = i; j < cells.size(); ++j) {
            auto& state = slots[ids[j]];
            unsigned d = directions[j], slot = state & 3, positive = d < 2;
            if (slot < 2) {
                unsigned bit = 1u << (slot+2);
                state = (state & ~bit) | (positive ? bit : 0);
            } else if (((state >> slot) & 1u) == positive) {
                auto& value = net[lineIndex(cells[j],d)];
                total -= std::abs(value);
                value += positive ? 1 : -1;
                total += std::abs(value);
            }
            state = (state & ~3u) | ((slot+1)&3);
            maximum = std::max(maximum,total);
        }
    }
    return maximum;
}

struct Scan {
    Walker walker;
    std::vector<std::uint8_t> directions;
    std::vector<std::uint8_t> seen = std::vector<std::uint8_t>(width*width);
    std::vector<int> touched;
    int startCell = Walker::origin;
    Clock start = 0, shortGaps = 0, rangeGaps = 0, exactGaps = 0, unresolved = 0;

    void finish() {
        check(directions.size() == walker.time-start,"gap length mismatch");
        if (directions.size() <= 4ull*walker.area) {
            ++shortGaps;
            return;
        }
        struct Line { Signed value=0, low=0, high=0; };
        std::array<Line,2*width> lines{};
        int cell = startCell;
        for (auto d : directions) {
            auto& line = lines[lineIndex(cell,d)];
            line.value += d<2 ? 1 : -1;
            line.low = std::min(line.low,line.value);
            line.high = std::max(line.high,line.value);
            if (!seen[cell]) {
                seen[cell] = 1;
                touched.push_back(cell);
            }
            cell += walker.delta[d];
        }
        check(cell == walker.cell,"gap endpoint mismatch");
        Signed ranges = 0;
        for (auto& line : lines) ranges += line.high-line.low;
        const Signed bound = (ranges + 2*Signed(touched.size()))/2;
        std::cout << start << ',' << walker.time << ',' << walker.area << ',' << touched.size()
                  << ',' << ranges << ',' << bound << ',';
        if (bound <= 2ll*walker.area) {
            ++rangeGaps;
            std::cout << "range,\n";
        } else if (directions.size() <= 12000) {
            const auto maximum = maximumSurplus(startCell,directions);
            if (maximum > 2ll*walker.area) ++unresolved; else ++exactGaps;
            std::cout << "exhaustive," << maximum << '\n';
        } else {
            ++unresolved;
            std::cout << "unresolved,\n";
        }
        for (int c : touched) seen[c] = 0;
        touched.clear();
    }
    void run(Clock end) {
        // Execute [0,end). At end inspect freshness without executing another move.
        while (walker.time < end) {
            if (walker.board[walker.cell] == 0) {
                if (walker.area) finish();
                walker.step();
                startCell = walker.cell;
                start = walker.time;
                directions.clear();
            } else {
                walker.step();
                directions.push_back(walker.heading);
            }
        }
        if (walker.area) finish();
        std::cerr << "end=" << end << " area=" << walker.area
                  << " final_cell_fresh=" << (walker.board[walker.cell] == 0)
                  << " short=" << shortGaps << " range=" << rangeGaps
                  << " exhaustive=" << exactGaps << " unresolved=" << unresolved << '\n';
    }
};

int main(int argc, char** argv) {
    check(argc == 2,"expected inclusive endpoint clock");
    std::cout << "opening,closing,area,departure_sites,prefix_ranges,pair_bound,method,exact_max_P\n";
    Scan scan;
    scan.run(std::stoull(argv[1]));
    return scan.unresolved ? 1 : 0;
}
