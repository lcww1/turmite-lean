// Independent blank replay. Recover gap clocks and the actual s and R using
// alternating coordinate axes and maximum signed subarray sums on each line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Count = std::int64_t;
constexpr int width = 8192, half = width/2;

static void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Row { Count start, end, area, sites, segments, range; };

struct Excursion {
    Count up = 0, down = 0, largest = 0;
    void step(int sign) {
        up = std::max<Count>(0,up+sign);
        down = std::max<Count>(0,down-sign);
        largest = std::max({largest,up,down});
    }
};

int main(int argc, char** argv) {
    require(argc==3,"verify-lap-gap-census END_CLOCK MEASURED_CSV");
    const Count end = std::stoll(argv[1]);
    require(end>0,"expected positive end clock");
    std::ifstream input(argv[2]);
    std::string line;
    require(bool(std::getline(input,line)),"missing range table");
    std::vector<Row> rows;
    while (std::getline(input,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream fields(line);
        Row r{};
        require(bool(fields>>r.start>>r.end>>r.area>>r.sites>>r.segments>>r.range),"invalid row");
        rows.push_back(r);
    }
    std::vector<std::uint8_t> phases(width*width), seen(width*width), gapSeen(width*width);
    std::vector<int> sites;
    std::array<Excursion,2*width> lines{};
    Count previous = -1, area = 0, shortGaps = 0;
    size_t row = 0;
    auto discover = [&](Count t,int pos) {
        if (seen[pos]) return;
        seen[pos]=1;
        if (previous>=0 && t-previous-1>2*area+1) {
            require(row<rows.size(),"long gap absent from ledger");
            const auto& r = rows[row++];
            require(r.start==previous+1 && r.end==t && r.area==area,"discovery clock or area mismatch");
            Count ranges=0;
            for (auto& l : lines) { ranges+=l.largest; l={}; }
            require(r.sites==Count(sites.size()) && r.range==ranges,"site or range mismatch");
            for (int c : sites) gapSeen[c]=0;
            sites.clear();
        } else if (previous>=0) ++shortGaps;
        previous=t;
        ++area;
    };
    int x=0,y=0,sign=1;
    for (Count t=0; t<end; ++t) {
        require(x>1-half && x<half-1 && y>1-half && y<half-1,"lattice guard reached");
        int pos=(y+half)*width+x+half;
        discover(t,pos);
        const bool horizontal = t%2==0;
        const bool right = (phases[pos]++ & 2)!=0;
        if (horizontal!=right) sign=-sign;
        if (row<rows.size() && t>=rows[row].start && t<rows[row].end) {
            lines[horizontal ? half+x : width+half+y].step(sign);
            if (!gapSeen[pos]) { gapSeen[pos]=1; sites.push_back(pos); }
        }
        if (horizontal) x+=sign; else y+=sign;
    }
    // A discovery at exactly END_CLOCK closes the last interval, without
    // executing the step there. Otherwise its gap is unfinished.
    const int finish=(y+half)*width+x+half;
    const bool fresh = !seen[finish];
    const Count unfinished = fresh ? 0 : end-previous-1;
    if (fresh) discover(end,finish);
    require(row==rows.size(),"unconsumed ledger rows");
    std::cout << "end=" << end << " completed=" << area-1 << " short=" << shortGaps
              << " matched=" << row << " unfinished=" << unfinished << '\n';
}
