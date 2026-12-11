// Count failures in physical completion order from a direction tape.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using N = std::uint64_t;
static void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

struct Line {
    N n = 0, positive = 0, flips[2]{}, sameInsideLap = 0, sameAcrossLaps = 0;
    N lastLap = 0;
    int lastCell = 0, lastSign = 0;
    void record(int cell, int sign, N lap) {
        if (n) {
            if (sign != lastSign) ++flips[(n-1) % 2];
            else if (lap == lastLap) {
                check(cell != lastCell, "equal exits reused a cell in a lap");
                ++sameInsideLap;
            } else ++sameAcrossLaps;
        }
        ++n;
        positive += sign == 1;
        lastLap = lap;
        lastCell = cell;
        lastSign = sign;
    }
};

int main(int argc, char** argv) {
    check(argc == 9 || argc == 10,
          "count-alignment TAPE OFFSET LENGTH START_X START_Y HEADING EXPECTED_FINAL_X EXPECTED_FINAL_Y [LINES_CSV]");
    const N offset = std::stoull(argv[2]), length = std::stoull(argv[3]);
    constexpr int width = 8192, half = width / 2, home = half * width + half;
    const int x = std::stoi(argv[4]), y = std::stoi(argv[5]);
    int heading = std::stoi(argv[6]);
    check(std::abs(x)<half-1 && std::abs(y)<half-1 && heading>=0 && heading<4,"invalid starting pose");
    int cell = home + y * width + x;
    const std::array<int, 4> delta{width,1,-width,-1};
    // Low two bits are the next local slot, the next two hold the first two signs.
    std::vector<std::uint8_t> slots(width * width);
    std::vector<Line> lines(2*width);
    std::ifstream f(argv[1],std::ios::binary);
    f.seekg(offset);
    N lap = 0;
    std::array<char,65536> buf;
    for (N i = 0; i < length;) {
        auto take = std::min<N>(length-i,buf.size());
        f.read(buf.data(),take);
        check(static_cast<N>(f.gcount()) == take, "short tape");
        for (N j = 0; j < take; ++j) {
            int d = static_cast<unsigned char>(buf[j]);
            check(d < 4 && (d % 2 != heading % 2), "invalid turn");
            int xi = cell % width, yi = cell / width;
            check(xi > 0 && xi < width-1 && yi > 0 && yi < width-1, "tape leaves guarded lattice");
            auto state = slots[cell];
            unsigned slot = state & 3, positive = d < 2;
            if (slot < 2) {
                unsigned bit = 1u << (slot+2);
                state = (state & ~bit) | (positive ? bit : 0);
            } else if (((state >> slot) & 1) == positive) {
                lines[(d % 2) ? xi : width+yi].record(cell, positive ? 1 : -1, lap);
            }
            slots[cell] = (state & ~3u) | ((slot+1) & 3);
            cell += delta[d];
            heading = d;
            lap += cell == home && heading == 0;
        }
        i += take;
    }
    check(cell%width-half==std::stoi(argv[7]) && cell/width-half==std::stoi(argv[8]),"wrong endpoint");
    N B=0,P=0,F=0,inside=0,across=0,diff=0,active=0;
    std::ofstream table;
    if (argc==10) {
        table.open(argv[9]);
        check(bool(table),"cannot open line table");
        table << "axis,coordinate,failures,positive,changes_even,changes_odd,same_inside_lap,same_across_laps\n";
    }
    for (unsigned i=0; i<lines.size(); ++i) {
        const auto& l=lines[i];
        if (!l.n) continue;
        ++active;
        B += l.n;
        P += std::max(l.positive,l.n-l.positive) - std::min(l.positive,l.n-l.positive);
        F += l.n - 2*std::max(l.flips[0],l.flips[1]);
        inside += l.sameInsideLap;
        across += l.sameAcrossLaps;
        diff += std::max(l.flips[0],l.flips[1]) - std::min(l.flips[0],l.flips[1]);
        check(l.n == 1+l.sameInsideLap+l.sameAcrossLaps+l.flips[0]+l.flips[1],"bad sign partition");
        if (argc==10) table << (i<width?"column":"row") << ',' << int(i%width)-half << ',' << l.n << ','
            << l.positive << ',' << l.flips[0] << ',' << l.flips[1] << ',' << l.sameInsideLap << ','
            << l.sameAcrossLaps << '\n';
    }
    check(F+diff==active+inside+across,"bad alignment identity");
    std::cout << "B="<<B<<" F="<<F<<" P="<<P<<" active_lines="<<active<<" same_in_lap="<<inside
              <<" same_across="<<across<<" parity_imbalance="<<diff<<" returns="<<lap
              <<" final_heading="<<heading<<'\n';
}
