// Independent direction-tape check. Equality of consecutive local turns
// recovers alignment without reading the symbol field or gap measurements.
#include "alignment_walker.hpp"
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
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
struct Site {
    int turn=-1, out=-1;
    int lastHeading=-1, lastRotor=-1, lastExit=-1;
    Range supplied;
};
struct Step {
    int site=-1, out=-1, turn=-1, lap=-1;
};

void audit(const std::filesystem::path& file, Clock a, Clock b, int x, int y, int h) {
    std::ifstream input(file,std::ios::binary);
    std::vector<unsigned char> tape(std::istreambuf_iterator<char>(input),{});
    check(tape.size()==b-a,"bad tape");
    constexpr int width=Walker::width, origin=width/2;
    const int dx[4]={0,1,0,-1}, dy[4]={1,0,-1,0};
    std::vector<int> ids(width*width,-1);
    std::vector<Site> sites;
    auto locate=[&](int u,int v) {
        check(u>=-origin && u<origin && v>=-origin && v<origin,"outside tape window");
        int& id=ids[(v+origin)*width+u+origin];
        if (id<0) {
            id=int(sites.size());
            sites.emplace_back();
        }
        return id;
    };
    std::vector<Range> lines(2*width);
    constexpr int offset=((origin+29)/30)*30, stride=(offset+origin+14)/30+1;
    std::vector<Range> centred(2*width*stride);
    int lap=0, pairs=0, changes=0, cancelled=0, relays=0;
    std::array<Step,4> recent{};
    for (int d:tape) {
        int turn=(d+4-h)%4;
        check(d<4 && (turn==1 || turn==3),"invalid turn");
        int j=locate(x,y), p=locate(x-dx[h],y-dy[h]);
        if (recent[0].lap==lap && recent[1].turn==recent[2].turn &&
            recent[2].turn==recent[3].turn) {
            check(j==recent[0].site && d==(recent[0].out+2)%4 &&
                  turn!=recent[3].turn,"three-turn transfer failed");
            ++relays;
        }
        recent={recent[1],recent[2],recent[3],Step{j,d,turn,lap}};
        auto& r=sites[j];
        if (r.turn==turn && r.out==d) {
            ++pairs;
            int sign=d<2 ? 1 : -1;
            auto& source=sites[p];
            if (source.lastHeading>=0 && source.lastHeading!=h) {
                check((source.lastHeading+2)%4==h,"nonadjacent receivers");
                bool opposite=(source.lastExit+2)%4==d;
                check((source.lastRotor==turn)==opposite,"shared source rule failed");
                ++changes;
                cancelled+=opposite;
            }
            source.lastHeading=h;
            source.lastRotor=turn;
            source.lastExit=d;
            source.supplied.add(sign);
            int line=d%2 ? origin+x : width+origin+y;
            int along=d%2 ? y : x;
            // Use a multiple of 30 so that zero lies at the centre.
            int group=(along+offset+14)/30;
            check(group>=0 && group<stride,"group index");
            lines[line].add(sign);
            centred[line*stride+group].add(sign);
        }
        r.turn=turn;
        r.out=d;
        x+=dx[d];
        y+=dy[d];
        h=d;
        lap+=!x && !y && !h;
    }
    int supplied=0, whole=0, cost=0;
    for (const auto& r:sites) supplied+=r.supplied.width();
    for (const auto& r:lines) whole+=r.width();
    for (const auto& r:centred) cost+=r.width();
    std::cout<<a<<','<<pairs<<','<<changes<<','<<cancelled<<','<<relays<<','
             <<supplied<<','<<whole<<','<<cost<<'\n';
}

int main(int argc,char** argv) {
    check(argc==2,"check-spatial-tapes TAPE_DIRECTORY");
    std::filesystem::path dir(argv[1]);
    std::ifstream windows(dir/"windows.txt");
    check(bool(windows),"no windows");
    std::cout<<"opening,pairs,receiver_changes,opposite_signs,three_turn_transfers,"
               "predecessor_ranges,C,w15_7\n";
    Clock key,a,b;
    int m,x,y,h;
    while (windows>>key>>a>>b>>m>>x>>y>>h)
        audit(dir/(std::to_string(key)+".bin"),a,b,x,y,h);
    check(windows.eof(),"invalid windows");
}
