// Finite discovery-gap census. Reuse the reviewed phase walker. No bit
// from a previous interval contributes to its edge or event counters.
#include "alignment_walker.hpp"
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,M=W/2;
int radius(int c) { return std::abs(c%W-M)+std::abs(c/W-M+1); }
struct Node {
    unsigned count=0;
    // Four incident edges modulo four, and the previous eligible exit.
    unsigned char edges=0,previous=0;
    void add(int d) {
        int shift=d*2;
        edges=(edges&~(3<<shift))|((((edges>>shift)+1)&3)<<shift);
    }
};
struct Line { int sites=0,score=0; };
struct Shell { int clips=0,all=0,phase=0,visible=0,light=0; };
struct Scan {
    Walker w;
    std::vector<Node> g=std::vector<Node>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<Shell> shell=std::vector<Shell>(W+4);
    std::vector<int> keys,touched,pairs;
    int high=0;
    std::ofstream profiles;
    void init(const std::string& anchor) {
        profiles.exceptions(std::ios::badbit|std::ios::failbit);
        profiles.open("profiles.csv");
        profiles<<"area,radius,clips,sites,light,phase,visible\n";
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
        int c=w.cell,odd=w.board[c]&1;
        w.step();
        int d=w.heading;
        auto& node=g[c];
        if(!node.count++) {
            touched.push_back(c);
            int k=d%2?c%W:W+c/W;
            if(!lines[k].sites++) keys.push_back(k);
        }
        // All directed exits at c use the same axis. Store the residues
        // here only. Incoming residues at any site are read at neighbours.
        node.add(d);
        if(odd && node.previous==4+d) pairs.push_back(c*4+d);
        node.previous=odd?0:4+d;
    }
    int overflow() {
        int o=0;
        for(int e:pairs) {
            int c=e/4,d=e%4,k=d%2?c%W:W+c/W;
            if(k==W+M-1) continue;
            bool out=(d<2)==(d%2?c%W>M:c/W>=M);
            auto& line=lines[k];
            int b=line.sites/8;
            line.score+=out?1:-1;
            if(line.score>b) {
                line.score=b; ++o;
                int r=radius(c)+1;
                check(out && radius(c+w.delta[d])==r,"landing");
                ++shell[r].clips;
                high=std::max(high,r);
            }
            if(line.score< -b) line.score=-b;
        }
        return o;
    }
    // Smallest common retreat for the quota, then smallest outer
    // excess with fixed retreat 12. Sites are used without replacement.
    using Field=int Shell::*;
    std::pair<int,int> distances(Field field,int o) const {
        int j=high+1,debt=0,d=0;
        for(int r=high;r>=0;--r) if(shell[r].clips) {
            debt+=64*shell[r].clips;
            while(debt>0 && j) debt-=shell[--j].*field;
            if(debt>0) return {-1,-1};
            d=std::max(d,r-j);
        }
        if(d>12) return {d,-1};
        int k=0,left=shell[0].*field,span=0,n=0;
        for(int r=0;r<=high;++r) if(shell[r].clips) {
            int need=64*shell[r].clips;
            if(k+12<r) {k=r-12;left=shell[k].*field;}
            while(need>0) {
                if(!left) {++k;check(k<=high,"ascending match");left=shell[k].*field;}
                int take=std::min(left,need);
                left-=take;need-=take;n+=take;
            }
            span=std::max(span,k-r);
        }
        check(n==64*o,"quota");
        return {d,span};
    }
    void measure(Clock a,unsigned laps,int o) {
        unsigned s32=0,phase=0,visible=0,odd=0,edges=0,zeroMin=0;
        for(int c:touched) {
            int r=radius(c);high=std::max(high,r);
            auto& u=shell[r];auto &v=g[c];
            unsigned incident=v.edges;
            for(int d=0;d<4;++d) {
                unsigned count=(g[c-w.delta[d]].edges>>(2*d))&3;
                incident|=count<<(2*d);
            }
            ++u.all;
            if(v.count<=32) {++s32; ++u.light;}
            if(v.count%4) {++phase; ++u.phase;}
            if(v.count%2) ++odd;
            if(incident) {++visible; ++u.visible;}
            else {
                check(v.count>=8 || v.count==4,"silent phase");
                if(!zeroMin || v.count<zeroMin) zeroMin=v.count;
            }
            if(v.edges) ++edges;
            check(!(v.count%4) || v.edges,"phase requires exit");
        }
        auto all=distances(&Shell::all,o),light=distances(&Shell::light,o);
        auto changed=distances(&Shell::phase,o),seen=distances(&Shell::visible,o);
        std::cout<<w.area<<','<<a<<','<<w.time<<','<<laps<<','<<touched.size()<<','<<s32<<','<<o
                 <<','<<odd<<','<<phase<<','<<edges<<','<<visible<<','<<zeroMin<<','<<high
                 <<','<<all.first<<','<<light.first<<','<<changed.first<<','<<seen.first
                 <<','<<all.second<<','<<light.second<<','<<changed.second<<','<<seen.second<<'\n';
        if((seen.first>0 && w.area>59300) || w.area==7472366 || w.area==8063730 ||
           w.area==55776 || w.area==94168 || w.area==1434966 || w.area==2538664 ||
           w.area==4043992 || w.area==7341034 || 64ULL*o>visible) {
            for(int r=0;r<=high;++r) {
                auto h=shell[r];
                profiles<<w.area<<','<<r<<','<<h.clips<<','<<h.all<<','<<h.light<<','<<h.phase
                        <<','<<h.visible<<'\n';
            }
        }
        std::fill(shell.begin(),shell.begin()+high+1,Shell{});
        high=0;
    }
    void run(Clock stop,unsigned area) {
        std::cout<<"area,opening,closing,returns,sites,light,O,odd,phase,edges,visible,hidden_min,radius,"
                    "d_all,d_light,d_phase,d_visible,t_all,t_light,t_phase,t_visible\n";
        int n=0,positive=0;
        std::cerr<<"begin "<<w.area<<' '<<w.time<<'\n';
        while(w.time<stop && w.area<area) {
            check(!w.board[w.cell],"not a discovery");
            w.step();
            Clock a=w.time;unsigned l=w.laps;
            while(w.board[w.cell] && w.time<stop) go();
            if(w.board[w.cell]) break;
            ++n;
            int o=w.laps==l?0:overflow();
            if(o) {measure(a,w.laps-l,o);++positive;}
            for(int k:keys) lines[k]=Line{};
            for(int c:touched) g[c]=Node{};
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
    check(argc==4,"radial_scan blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
