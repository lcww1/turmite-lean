// Cross-check the long-gap replay from directions. Recover phase alignment
// from two equal consecutive turns and track the minimal moving interval
// containing the true cumulative score, as in LineOverflow.lean.
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Tick=std::uint64_t;
void require(bool ok) { if(!ok) throw std::runtime_error("tape check failed"); }

struct Stream {
    int sites=0;
    std::vector<signed char> signs;
};
using Row=std::vector<int>;

void verify(std::istream& tape,Tick a,Tick b,int x,int y,int h,const Row& row) {
    constexpr int half=4096, width=2*half;
    std::vector<unsigned char> previous(width*width);
    std::map<std::pair<bool,int>,Stream> lines;
    int returns=0,upper=0,visits=0,empty=0,extra=0,peak=0,orphan=0,q=0,south=0,sites=0;
    for(Tick t=a;t<b;++t) {
        int d=tape.get(),turn=(d-h+4)%4;
        require(0<=d && d<4 && (turn==1 || turn==3) && std::abs(x)<half && std::abs(y)<half);
        auto& last=previous[(half+y)*width+x+half];
        bool vertical=d%2==0;
        auto& stream=lines[{vertical,vertical?y:x}];
        if(!last) { ++stream.sites; ++sites; }
        if(returns%2 && !y && x && !vertical) ++visits;
        if(y==-1 && vertical) {
            if(!x) south+=d==2;
            else orphan+=returns%2 && !last;
        }
        if(last==4*turn+d) {
            if(y==-1 && vertical) q+=d==2;
            else stream.signs.push_back(d<2 ? 1:-1);
        }
        last=4*turn+d;
        x+=(d==1)-(d==3);
        y+=(d==0)-(d==2);
        h=d;
        if(x==0 && y==0 && d==0) {
            if(returns%2) {
                upper+=visits;
                empty+=!visits;
                extra+=std::max(0,visits-1);
                peak=std::max(peak,visits);
                visits=0;
            }
            ++returns;
        }
    }
    require(tape.peek()==std::char_traits<char>::eof());
    int space=0,pos=0,neg=0,spill=0,ranges=0,pairs=0;
    for(auto& [key,line]:lines) {
        if(key.first && key.second==-1) continue;
        int bnd=line.sites/8,p=0,n=0,score=0,lo=0,hi=0;
        for(int d:line.signs) {
            score+=d;
            lo=std::min(lo,score);
            hi=std::max(hi,score);
            int old=p;
            p=std::max(p,score+n-bnd);
            n=std::max(n,old-score-bnd);
        }
        space+=bnd;
        pos+=p;
        neg+=n;
        spill+=std::max(p,n);
        ranges+=hi-lo;
        pairs+=int(line.signs.size());
    }
    Row totals{sites,returns,south,q,returns/2,upper,orphan,empty,extra,peak,
               lines[{true,-1}].sites,ranges,pairs};
    Row cost{space,pos,neg,spill};
    require(std::equal(totals.begin(),totals.end(),row.begin()+1));
    require(std::equal(cost.begin(),cost.end(),row.begin()+19));
    std::cout<<a<<" upper="<<upper<<" Q="<<q<<" space="<<space<<" spill="<<spill<<"\n";
}
}

int main(int argc,char**argv) {
    if(argc!=3) throw std::runtime_error("check-traffic-tapes TAPE_DIRECTORY TRAFFIC_CSV");
    std::filesystem::path dir(argv[1]);
    std::ifstream table(argv[2]),windows(dir/"windows.txt");
    std::map<Tick,Row> stats;
    std::string line;
    require(bool(std::getline(table,line)));
    while(std::getline(table,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream data(line);
        Tick start;
        require(bool(data>>start));
        auto& row=stats[start];
        int x;
        while(data>>x) row.push_back(x);
        require(row.size()==39);
    }
    Tick key,a,b;
    int m,x,y,h,count=0;
    while(windows>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir/(std::to_string(key)+".bin"),std::ios::binary);
        auto& row=stats.at(a);
        require(row.front()==m);
        verify(tape,a,b,x,y,h,row);
        ++count;
    }
    require(windows.eof() && count==4);
}
