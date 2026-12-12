// Recover phase-aligned pairs from chronological direction tapes. LLRR
// repeats the turn from an even phase and switches it from an odd phase.
// A lone read needs no starting phase since it cannot form an internal pair.
#include "alignment_walker.hpp"
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>

using Count = std::int64_t;
struct Site {
    int lap = -1;
    int previous = -1;
    int lastTurn = -1;
    // Until a second read arrives, both starting parities remain possible.
    int expectedRepeat = -1;
};

struct Line {
    Count positive = 0, negative = 0, raw = 0, residual = 0;
    Count low = 0, high = 0, residualLow = 0, residualHigh = 0;
    Count adjacent = 0, delayed = 0;
    void update(int sign, bool reinforces, bool nextLap) {
        raw += sign;
        if (reinforces) {
            if (nextLap) adjacent+=sign;
            else delayed+=sign;
            if (sign==1) ++positive;
            else ++negative;
        }
        Count paired = positive-negative;
        residual = raw-2*paired;
        low = std::min(low,paired);
        high = std::max(high,paired);
        residualLow = std::min(residualLow,residual);
        residualHigh = std::max(residualHigh,residual);
    }
};

void audit(const std::filesystem::path& path, Clock start, Clock end, int x, int y, int heading) {
    std::ifstream file(path,std::ios::binary);
    check(bool(file),"missing direction tape");
    std::vector<unsigned char> tape(std::istreambuf_iterator<char>(file), {});
    check(tape.size()==end-start, "tape length mismatch");
    std::vector<int> index(Walker::width*Walker::width,-1);
    std::vector<Site> sites;
    std::vector<Line> lines(2*Walker::width);
    int lap = 0;
    Count doubles=0, cancelled=0, adjacent=0, delayed=0;
    const int dx[4]{0,1,0,-1}, dy[4]{1,0,-1,0};
    for (int d : tape) {
        int turn = (d+4-heading)%4;
        check(d<4 && (turn==1 || turn==3), "invalid turn");
        int col=x+Walker::half, row=y+Walker::half;
        check(col>=0 && col<Walker::width && row>=0 && row<Walker::width, "tape outside window");
        int& id=index[row*Walker::width+col];
        if (id<0) {
            id=int(sites.size());
            sites.emplace_back();
        }
        Site& site=sites[id];
        bool repeat=turn==site.lastTurn;
        if (site.expectedRepeat>=0)
            check(repeat==bool(site.expectedRepeat), "turn phase mismatch");
        bool reinforces=false;
        if (site.lap==lap) check(repeat,"double visit straddled two rotor phases");
        if (site.previous>=0 && repeat) {
            int delay=lap-site.lap;
            reinforces=delay%2==1;
            check(d==(reinforces ? site.previous : (site.previous+2)%4), "lap pair law failed");
            if (delay==0) ++doubles;
            else if (!reinforces) ++cancelled;
            else if (delay==1) ++adjacent;
            else ++delayed;
        }
        if (site.previous>=0) site.expectedRepeat=!repeat;
        site.lastTurn=turn;
        site.previous=d;
        lines[d%2 ? col : Walker::width+row].update(d<2 ? 1 : -1, reinforces,lap==site.lap+1);
        site.lap=lap;
        x+=dx[d];
        y+=dy[d];
        heading=d;
        if (!x && !y && !heading) ++lap;
    }
    Count net=0, remaining=0, pairRange=0, tailRange=0, nextNet=0, laterNet=0;
    for (const auto& line : lines) {
        net+=std::abs(line.positive-line.negative);
        nextNet+=std::abs(line.adjacent);
        laterNet+=std::abs(line.delayed);
        remaining+=std::abs(line.residual);
        pairRange+=line.high-line.low;
        tailRange+=line.residualHigh-line.residualLow;
    }
    const auto& zero=lines[Walker::half];
    Count unmatched=Count(tape.size())-2*(doubles+cancelled+adjacent+delayed);
    check(0<=unmatched && unmatched<=2*Count(sites.size()), "invalid unmatched count");
    std::cout << start << ',' << sites.size() << ',' << doubles << ',' << cancelled << ','
              << adjacent << ',' << delayed << ',' << unmatched << ',' << net << ',' << remaining
              << ',' << pairRange << ',' << tailRange << ',' << zero.positive << ',' << zero.negative
              << ',' << zero.residual << ',' << nextNet << ',' << laterNet
              << ',' << zero.adjacent << ',' << zero.delayed << '\n';
}

int main(int argc, char** argv) {
    check(argc==2,"check-single-pass-pairs TAPE_DIRECTORY");
    std::filesystem::path dir(argv[1]);
    std::ifstream windows(dir/"windows.txt");
    check(bool(windows),"missing window list");
    std::cout << "opening,sites,doubles,cancelled,adjacent,delayed,unmatched,absolute_pairs,"
                 "absolute_tail,pair_range,tail_range,zero_east,zero_west,zero_tail,adjacent_net,delayed_net,zero_adjacent,zero_delayed\n";
    Clock label, start, end;
    int area, x, y, h;
    while (windows >> label >> start >> end >> area >> x >> y >> h)
        audit(dir/(std::to_string(label)+".bin"),start,end,x,y,h);
    check(windows.eof(),"malformed window list");
}
