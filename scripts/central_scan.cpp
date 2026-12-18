// Critical widths on the original, unclipped outward score of each line.
// Each gap starts with empty event, source and directional histories.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
constexpr int W=Walker::width,M=W/2;
int radius(int c) { return std::abs(c%W-M)+std::abs(c/W-M+1); }
int key(int c,int d) { return d%2?c%W:W+c/W; }
struct Pair { int code,width; };
struct Source { int n=0,last=0; };
struct Band { int clips=0,all=0,visible=0; };
struct Line {
    int sites=0,f=0,lo=0,kept=0,in=0,out=0;
    // One suffix minimum for each level reached but currently above f.
    std::vector<int> low;
    int last=0,n=0,nonrise=0,record=0,reuse=0,absorbed=0,furthest=0;
    bool advance(bool plus,int& threshold,bool& fresh) {
        int b=sites/8;
        if(!plus) {
            low.push_back(--f);
            lo=std::min(lo,f);kept=std::max(kept-1,-b);
            ++in;
            return false;
        }
        ++out;++f;
        fresh=low.empty();
        int bottom=fresh?lo:low.back();
        if(!fresh) {
            low.pop_back();
            if(!low.empty()) low.back()=std::min(low.back(),bottom);
        }
        threshold=std::max(fresh?f:0,(f-bottom+1)/2);
        bool clip=++kept>b;
        if(clip) kept=b;
        check(clip==(threshold>b),"critical width");
        return clip;
    }
};
struct Scan {
    Walker w;
    std::vector<unsigned> g=std::vector<unsigned>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> keys,touched;
    std::vector<Pair> pairs;
    std::ofstream profiles;
    void init(const std::string& anchor) {
        profiles.exceptions(std::ios::badbit|std::ios::failbit);
        profiles.open("lines.csv");
        profiles<<"area,axis,index,sites,plus,minus,clips,record,reuse,nonrise,absorbed,extra\n";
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
        int d=w.heading,k=key(c,d);
        unsigned v=g[c];
        if(!v) {
            touched.push_back(c);
            if(!lines[k].sites++) keys.push_back(k);
        }
        if(odd && int(v&7)==4+d && k!=W+M-1) pairs.push_back({c*4+d,lines[k].sites/8});
        // Previous eligible exit, positive exits mod 4, all exits mod 4.
        g[c]=(odd?1:4+d)|((((v>>3)+(d<2))&3)<<3)|((((v>>5)+1)&3)<<5);
    }
    bool measure(Clock a,unsigned laps) {
        std::array<Band,W/512+2> bands{};
        std::unordered_map<int,Source> source;
        int o=0,peak=0,record=0,repeatRecord=0,repeatNonrise=0,mult=0,origin=0;
        int nonrise=0,absorbed=0,plus1=0,plus8=0,plus64=0,twice=0,extra=0,flat=0;
        for(auto p:pairs) {
            int c=p.code/4,d=p.code%4,k=key(c,d);
            bool plus=(d<2)==(d%2?c%W>M:c/W>=M);
            Line& l=lines[k];
            bool fresh=false;
            int t=0,b=l.sites/8;
            if(!l.advance(plus,t,fresh)) {
                if(t>p.width && radius(c)+1<512) {++l.absorbed;++absorbed;}
                continue;
            }
            int r=radius(c)+1;
            check(plus && radius(c+w.delta[d])==r && t>p.width,"landing");
            ++o;++bands[r/512].clips;peak=std::max(peak,r);
            if(r>=512) continue;
            bool primary=fresh && l.f>b;
            record+=primary;l.record+=primary;
            if(l.n && l.last>=l.f) {
                ++l.nonrise;++nonrise;
                check(!fresh,"repeat high");
            }
            l.last=l.f;++l.n;
            auto& src=source[c];
            if(src.n) {
                ++l.reuse;
                repeatRecord+=primary;
                repeatNonrise+=src.last>=l.f;
            }
            src.last=l.f;mult=std::max(mult,++src.n);
            origin+=c==w.origin;
            plus1+=t>b+1;plus8+=t>b+8;plus64+=t>b+64;twice+=t>2*b;
            l.furthest=std::max(l.furthest,t-b);
            extra=std::max(extra,t-b);
            flat+=p.width==b;
        }
        if(!o) return false;
        int visible=0,margin=1<<30,loss=0,active=0;
        for(int c:touched) {
            int v=(c%W+c/W)%2;
            unsigned before=g[c-w.delta[v]],after=g[c+w.delta[v]];
            bool seen=(g[c]>>3) || ((before>>3)&3) || (((after>>5)-(after>>3))&3);
            auto& band=bands[(radius(c)+12)/512];
            ++band.all;band.visible+=seen;visible+=seen;
        }
        for(auto u:bands) if(u.clips) {
            margin=std::min(margin,u.visible-64*u.clips);
            if(u.clips>=12) loss+=std::max(0,65*u.clips-u.all-11);
        }
        auto& z=bands[0];auto& x=lines[M];
        for(int k:keys) {
            Line& l=lines[k];
            if(!l.n) continue;
            ++active;
            check((2LL*(l.sites/8)+1)*l.nonrise<=std::min(l.in,l.out),"swing cost");
            profiles<<w.area<<','<<(k>=W)<<','<<k%W-M<<','<<l.sites<<','<<l.out<<','<<l.in
                    <<','<<l.n<<','<<l.record<<','<<l.reuse<<','<<l.nonrise<<','<<l.absorbed
                    <<','<<l.furthest<<'\n';
        }
        std::cout<<w.area<<','<<a<<','<<w.time<<','<<laps<<','<<touched.size()<<','<<o<<','<<visible
                 <<','<<peak<<','<<margin<<','<<loss<<','<<z.clips<<','<<z.all<<','<<z.visible
                 <<','<<active<<','<<source.size()<<','<<mult<<','<<record<<','<<repeatRecord
                 <<','<<nonrise<<','<<repeatNonrise<<','<<x.n<<','<<x.reuse<<','<<x.record
                 <<','<<origin<<','<<absorbed<<','<<flat<<','<<plus1<<','<<plus8<<','<<plus64
                 <<','<<twice<<','<<extra<<'\n';
        return true;
    }
    void run(Clock stop,unsigned area) {
        std::cout<<"area,opening,closing,returns,sites,O,visible,R,w512,loss,D,A,V,active,sources,mult,"
                   "record,reuse_record,nonrise,source_nonrise,x0,x0_reuse,x0_record,origin,absorbed,"
                   "fixed,plus1,plus8,plus64,twice,extra\n";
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
    check(argc==4,"central_scan blank|anchor end_time end_area");
    Scan s;
    s.init(argv[1]);
    s.run(std::stoull(argv[2]),unsigned(std::stoul(argv[3])));
}
