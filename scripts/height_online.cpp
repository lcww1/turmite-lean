// No look-ahead. Recompute the line threshold on each first local
// departure, maintaining both raw maxima independently of the width.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,M=W/2;
using Z=std::int64_t;
struct Line {
    int sites=0,f=0,low=0,top=0,rise=0;
    int excess() const {
        int b=sites/8;
        return std::max({0,top-b,rise-2*b});
    }
};
struct Scan {
    Walker w;
    std::vector<unsigned char> g=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched;
    void init(const std::string& anchor) {
        if(anchor=="blank") return;
        int x,y,width;
        std::string word;
        std::ifstream in(anchor,std::ios::binary);
        check(bool(in>>word>>w.time>>w.area>>x>>y>>w.heading>>w.laps>>width),"anchor");
        check(width==W && word=="LLRR" && in.get()=='\n',"header");
        w.cell=w.origin+x+y*W;
        in.read(reinterpret_cast<char*>(w.board.data()),W*W);
        check(in.gcount()==W*W && in.get()==-1 && !w.board[w.cell],"board");
    }
    void run(Clock stop,unsigned area) {
        int complete=0,positive=0;
        std::cerr<<"begin "<<w.area<<' '<<w.time<<'\n';
        std::cout<<"area,opening,closing,returns,sites,U,gross,released1,released2,peak_U,"
                   "peak_sites,peak_time,shortage,first_fail,last_fail,flat_gain,flat_sites,"
                   "flat_start,flat_end,base,final_peak\n";
        while(w.time<stop && w.area<area) {
            check(!w.board[w.cell],"discovery");
            w.step();
            Clock a=w.time,at=0,firstFail=0,lastFail=0,when=0,start=0,finish=0,finalPeak=0;
            unsigned laps=w.laps;
            Z u=0,gross=0,one=0,two=0,peak=0,pop=0,deficit=0;
            Z flat=0,flatSites=0,initial=0,base=0;
            while(w.board[w.cell] && w.time<stop) {
                int c=w.cell,turn=w.board[c]&2,x=w.x(),y=w.y();
                w.step();
                int d=w.heading,k=d%2?c%W:W+c/W,tag=1+2*turn+d;
                unsigned prev=g[c];
                g[c]=tag;
                auto& l=lines[k];
                if(!prev) {
                    touched.push_back(c);
                    int before=l.excess();
                    if(!l.sites++) keys.push_back(k);
                    int release=before-l.excess();
                    check(0<=release && release<=2,"release");
                    one+=release==1;two+=release==2;
                    u-=release;
                    initial=u;when=w.time-a;
                } else if(prev==unsigned(tag) && k!=W+M-1) {
                    bool out=(d<2)==(d%2?x>0:y>=0);
                    l.f+=out?1:-1;
                    l.low=std::min(l.low,l.f);
                    if(!out || std::abs(x)+std::abs(y+1)>=511) continue;
                    int before=l.excess();
                    l.top=std::max(l.top,l.f);
                    l.rise=std::max(l.rise,l.f-l.low);
                    int delta=l.excess()-before;
                    if(!delta) continue;
                    u+=delta;gross+=delta;
                    Z s=touched.size();
                    check(u<=1000000,"ratio overflow");
                    if(!pop || u*u*pop>peak*peak*s) {
                        peak=u;pop=s;at=w.time-a;
                    }
                    if(u*u>30*s) {
                        if(!firstFail) firstFail=w.time-a;
                        lastFail=w.time-a;
                        deficit=std::max(deficit,u*u-30*s);
                    }
                    if(u-initial>flat) {
                        flat=u-initial;flatSites=s;base=initial;start=when;finish=w.time-a;
                    }
                    finalPeak=w.time-a;
                }
            }
            if(w.board[w.cell]) break;
            ++complete;
            if(peak) {
                ++positive;
                check(u+one+2*two==gross && w.laps>laps,"balance");
                std::cout<<w.area<<','<<a<<','<<w.time<<','<<w.laps-laps<<','<<touched.size()
                         <<','<<u<<','<<gross<<','<<one<<','<<two<<','<<peak<<','<<pop<<','<<at
                         <<','<<deficit<<','<<firstFail<<','<<lastFail<<','<<flat<<','<<flatSites
                         <<','<<start<<','<<finish<<','<<base<<','<<finalPeak<<'\n';
            }
            for(int k:keys) lines[k]=Line{};
            for(int c:touched) g[c]=0;
            keys.clear();touched.clear();
            if(complete%100000==0) {std::cout.flush();std::cerr<<w.area<<' '<<w.time<<'\n';}
        }
        check(bool(std::cout.flush()),"table");
        std::cerr<<"end "<<w.area<<' '<<w.time<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
                 <<' '<<w.laps<<" complete "<<complete<<" positive "<<positive<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==4,"height_online blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
