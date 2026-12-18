// Raw score test, independent of the clipped counters. Detect aligned
// pairs by equality of two successive turns and departure directions.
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
struct Line {
    int sites=0,f=0,peak=0,low=0,falls=0,h=0,recovery=0;
    void advance(bool out,int c) {
        int b=sites/8;
        f+=out?1:-1;
        low=std::min(low,f);
        if(f+2*b<peak) {++falls;peak=f;}
        else peak=std::max(peak,f);
        if(out && radius(c)+1<512) {
            recovery=std::max(recovery,f-low-2*b);
            h=std::max({h,f-b,recovery});
        }
    }
};
struct Scan {
    Walker w;
    std::vector<unsigned char> g=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched,pairs;
    std::ofstream profiles;
    void init(const std::string& anchor) {
        profiles.exceptions(std::ios::badbit|std::ios::failbit);
        profiles.open("lines.csv");
        profiles<<"area,axis,index,sites,H,K,J\n";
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
        for(int code:pairs) {
            int c=code/4,d=code%4;
            bool plus=(d<2)==(d%2?c%W>M:c/W>=M);
            lines[key(c,d)].advance(plus,c);
        }
        long long h=0,extra=0;
        int active=0;
        for(int k:keys) {
            auto& l=lines[k];
            if(l.h) {
                ++active;h+=l.h;extra+=1LL*l.recovery*l.falls;
                profiles<<w.area<<','<<(k>=W)<<','<<k%W-M<<','<<l.sites<<','<<l.h<<','
                        <<l.recovery<<','<<l.falls<<'\n';
            }
        }
        if(!h) return false;
        std::cout<<w.area<<','<<a<<','<<w.time<<','<<laps<<','<<touched.size()<<','<<active
                 <<','<<h<<','<<extra<<','<<h+extra<<'\n';
        return true;
    }
    void run(Clock stop,unsigned area) {
        std::cout<<"area,opening,closing,returns,sites,lines,H,JK,envelope\n";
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
        profiles.close();
        std::cerr<<"end "<<w.area<<' '<<w.time<<' '<<w.x()<<' '<<w.y()<<' '<<w.heading
                 <<' '<<w.laps<<" complete "<<n<<" positive "<<positive<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==4,"central_swing blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
