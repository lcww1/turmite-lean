// Second evaluation. Recognize aligned pairs by repeated physical turns.
// Upper estimates sample simultaneous raw excess and subsequent drawdowns.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,M=W/2;
int radius(int c) { return std::abs(c%W-M)+std::abs(c/W-M+1); }
int key(int c,int d) { return d%2?c%W:W+c/W; }
using Z=std::int64_t;
struct Line {
    int sites=0,f=0,low=0,high=0,h=0,price=0,anchor=0;
    int room() const { return std::max(0,f-price); }
    int reverse(int v) const { return std::clamp(v-f,0,h); }
};
struct Scan {
    Walker w;
    std::vector<unsigned char> g=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched,pairs;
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
    void go() {
        int c=w.cell,turn=(w.board[c]&2);
        w.step();
        int d=w.heading,k=key(c,d);
        if(!g[c]) {
            touched.push_back(c);
            if(!lines[k].sites++) keys.push_back(k);
        }
        int tag=4+2*turn+d;
        if(g[c]==tag && k!=W+M-1) pairs.push_back(4*c+d);
        g[c]=tag;
    }
    bool measure(Clock a,unsigned laps) {
        Z u=0,current=0,withdrawn=0,draw=0,paid=0,spent=0,gross=0,decline=0;
        Z high=0,at=0,remote=0;
        for(int k:keys) lines[k].price=lines[k].sites/8;
        for(int code:pairs) {
            int c=code/4,d=code%4;
            bool out=(d<2)==(d%2?c%W>M:c/W>=M);
            auto& l=lines[key(c,d)];
            int b=l.sites/8;
            current-=l.room();
            withdrawn-=l.reverse(l.anchor);
            draw-=l.reverse(l.high);
            l.f+=out?1:-1;
            l.high=std::max(l.high,l.f);
            l.low=std::min(l.low,l.f);
            l.price=std::min(b,l.low+2*b);
            int r=l.room(),delta=0;
            if(out && radius(c)<511 && r>l.h) {
                delta=r-l.h;l.h=r;l.anchor=l.f;
            }
            current+=r;
            withdrawn+=l.reverse(l.anchor);
            draw+=l.reverse(l.high);
            if(delta) {
                u+=delta;
                paid+=delta*(2*current-delta);
                spent+=2*delta*withdrawn;
                gross+=2*delta*draw;
                decline=std::max(decline,withdrawn);
                at=std::max(at,current);
                remote=std::max(remote,draw);
            }
            high=std::max(high,current);
        }
        if(!u) return false;
        check(u*u<=paid+spent && spent<=gross,"raw envelope");
        std::cout<<w.area<<','<<a<<','<<w.time<<','<<laps<<','<<touched.size()<<','<<u
                 <<','<<paid<<','<<spent<<','<<gross<<','<<high<<','<<at<<','<<decline
                 <<','<<remote<<'\n';
        return true;
    }
    void run(Clock stop,unsigned area) {
        std::cout<<"area,opening,closing,returns,sites,U,raw_live,raw_back,raw_drop,full,"
                   "at_records,withdrawn,drop\n";
        int n=0,positive=0;
        std::cerr<<"begin "<<w.area<<' '<<w.time<<'\n';
        while(w.time<stop && w.area<area) {
            check(!w.board[w.cell],"not a discovery");
            w.step();
            Clock a=w.time;unsigned l=w.laps;
            while(w.board[w.cell] && w.time<stop) go();
            if(w.board[w.cell]) break;
            ++n;
            if(w.laps>l && measure(a,w.laps-l)) ++positive;
            for(int k:keys) lines[k]=Line{};
            for(int c:touched) g[c]=0;
            keys.clear();touched.clear();pairs.clear();
            if(n%100000==0) {std::cout.flush();std::cerr<<w.area<<' '<<w.time<<'\n';}
        }
        check(bool(std::cout.flush()),"table");
        std::cerr<<"end "<<w.area<<' '<<w.time<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
                 <<' '<<w.laps<<" complete "<<n<<" positive "<<positive<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==4,"height_raw blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
