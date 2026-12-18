// Compare simultaneous heights with the excess accrued at different clocks.
// The final tolerance applies at every prefix, including the growth test.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Z=std::int64_t;
constexpr int W=Walker::width,M=W/2;
int radius(int c) { return std::abs(c%W-M)+std::abs(c/W-M+1); }
int key(int c,int d) { return d%2?c%W:W+c/W; }
struct Pair { int code,seen; unsigned tick; };
struct Line {
    int sites=0,f=0,low=0,h=0,live=0,room=0;
    unsigned bottom=0,from=0,end=0;
    int gain=0;
};
struct Scan {
    Walker w;
    std::vector<unsigned char> g=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched;
    std::vector<Pair> pairs;
    std::ofstream profiles;
    void init(const std::string& anchor) {
        profiles.exceptions(std::ios::badbit|std::ios::failbit);
        profiles.open("lines.csv");
        profiles<<"area,axis,index,sites,H,from,end,gain,live\n";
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
    void go(Clock a) {
        int c=w.cell,odd=w.board[c]&1;
        w.step();
        int d=w.heading,k=key(c,d);
        if(!g[c]) {
            touched.push_back(c);
            if(!lines[k].sites++) keys.push_back(k);
        }
        if(odd && g[c]==4+d && k!=W+M-1) {
            check(w.time-a<=0xffffffffULL,"gap clock");
            pairs.push_back({4*c+d,int(touched.size()),unsigned(w.time-a)});
        }
        g[c]=odd?1:4+d;
    }
    bool measure(Clock a,unsigned laps) {
        Z h=0,live=0,maxLive=0,full=0,maxFull=0,held=0,faded=0;
        Z adjacent=0,afade=0,diag=0,miss=0,opening=0;
        Z worst=0,at=0,size=0;
        int count=0,lastSeen=0;
        unsigned tick=0,top=0;
        for(auto p:pairs) {
            int c=p.code/4,d=p.code%4,k=key(c,d);
            bool plus=(d<2)==(d%2?c%W>M:c/W>=M);
            Line& r=lines[k];
            int b=r.sites/8;
            r.f+=plus?1:-1;
            if(r.f<r.low) {r.low=r.f;r.bottom=p.tick;}
            full-=r.room;
            r.room=std::max(0,r.f-b+std::max(0,-r.low-b));
            full+=r.room;
            maxFull=std::max(maxFull,full);
            live-=r.live;
            int delta=0;
            if(plus && r.room>r.h && radius(c)+1<512) {
                delta=r.room-r.h;
                r.h=r.room;
                r.from=r.low< -b?r.bottom:0;
                r.end=p.tick;
                r.gain=r.f-(r.from?r.low:0);
            }
            r.live=std::min(r.h,r.room);
            live+=r.live;
            if(live>maxLive) {maxLive=live;top=p.tick;}
            if(!delta) continue;
            ++count;h+=delta;lastSeen=p.seen;
            held+=delta*(2*live-delta);
            faded+=2*delta*(h-live);
            // A pair of heights on neighbouring lines enters when its
            // later member arrives. Do not assume the earlier one persists.
            for(int i:{k-1,k+1}) {
                adjacent+=2LL*delta*lines[i].h;
                afade+=2LL*delta*(lines[i].h-lines[i].live);
            }
            if(!size || h*h*size>at*at*p.seen) {
                at=h;size=p.seen;tick=p.tick;
            }
            worst=std::max(worst,h*h-30*p.seen);
        }
        if(!h) return false;
        int active=0,edges=0;
        Z border=0;
        for(int k:keys) {
            auto& r=lines[k];
            if(!r.h) continue;
            ++active;
            diag+=1LL*r.h*r.h;
            miss+=r.h-r.live;
            if(!r.from) opening+=r.h;
            if(lines[k+1].h) {
                ++edges;border+=2LL*r.h*lines[k+1].h;
            }
            profiles<<w.area<<','<<(k>=W)<<','<<k%W-M<<','<<r.sites<<','<<r.h
                    <<','<<r.from<<','<<r.end<<','<<r.gain<<','<<r.live<<'\n';
        }
        check(held+faded==h*h && miss+live==h && maxLive<=h,"clock split");
        check(adjacent==border && afade<=faded && adjacent+diag<=h*h,"edge split");
        std::cout<<w.area<<','<<a<<','<<w.time<<','<<laps<<','<<touched.size()
                 <<','<<h<<','<<active<<','<<count<<','<<opening<<','<<edges<<','<<diag
                 <<','<<adjacent<<','<<afade<<','<<held<<','<<faded<<','<<live<<','<<maxLive
                 <<','<<top<<','<<maxFull<<','<<lastSeen<<','<<at<<','<<size<<','<<tick
                 <<','<<worst<<'\n';
        return true;
    }
    void run(Clock stop,unsigned area) {
        std::cout<<"area,opening,closing,returns,sites,U,lines,records,initial,edges,diag,adjacent,"
                   "adj_faded,held,faded,last_live,max_live,live_time,full,last_sites,peak_U,"
                   "peak_sites,peak_time,shortage\n";
        int n=0,positive=0;
        std::cerr<<"begin "<<w.area<<' '<<w.time<<'\n';
        while(w.time<stop && w.area<area) {
            check(!w.board[w.cell],"not a discovery");
            w.step();
            Clock a=w.time;unsigned l=w.laps;
            while(w.board[w.cell] && w.time<stop) go(a);
            if(w.board[w.cell]) break;
            ++n;
            if(w.laps>l && measure(a,w.laps-l)) ++positive;
            for(int k:keys) lines[k]=Line{};
            for(int c:touched) g[c]=0;
            keys.clear();touched.clear();pairs.clear();
            if(n%100000==0) {std::cout.flush();std::cerr<<w.area<<' '<<w.time<<'\n';}
        }
        check(bool(std::cout.flush()),"table");
        profiles.close();
        std::cerr<<"end "<<w.area<<' '<<w.time<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
                 <<' '<<w.laps<<" complete "<<n<<" positive "<<positive<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==4,"height_scan blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
