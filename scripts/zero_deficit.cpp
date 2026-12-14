// Audit how a line regains its threshold and what a bounded deficit remembers.
#include "alignment_walker.hpp"
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,H=W/2;
struct Hit { int lap,code; }; // signed cell index, + for outward
struct Line { int sites=0; std::vector<Hit> hits; };

struct Run {
    std::vector<int> prior=std::vector<int>(W*W,-1);
    Walker w;
    Clock start=0;
    unsigned first=0,skipped=0,measured=0;
    std::vector<unsigned> reads=std::vector<unsigned>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> touched,keys;
    void step() {
        const int c=w.cell,phase=w.board[c],lap=int(w.laps-first);
        w.step();
        unsigned d=w.heading;
        int k=d%2 ? c%W : W+c/W;
        auto& v=reads[c];
        if(!v) {
            touched.push_back(c);
            if(!lines[k].sites++) keys.push_back(k);
        }
        if((phase&1) && (v&7u)==4+d && k!=W+H-1) {
            bool pos=d%2 ? c%W>H : c/W>=H;
            lines[k].hits.push_back({lap,(d<2)==pos ? c : -c});
        }
        v=(v&~7u)+8+((phase&1)?1:4+d);
    }
    void close() {
        int r=int(w.laps-first);
        if(!r) {
            for(int k:keys) check(lines[k].hits.empty(),"repeat within one lap");
            ++skipped;
        } else {
            ++measured;
            measure();
        }
        for(int c:touched) {reads[c]=0; prior[c]=-1;}
        for(int k:keys) {
            auto& l=lines[k]; l.hits.clear(); l.sites=0;
        }
        keys.clear(); touched.clear();
    }
    void measure() {
        int light=0,A=0,B=0,n=0,seed=0,tie=0,next=0,wait=0,balanced=0,streaks=0;
        int caps[9]={},reused=0,forced=0,supply=0,against=0,longest=0,largest=0;
        for(int c:touched) light+=(reads[c]>>3)<=32;
        for(int k:keys) {
            const auto& line=lines[k];
            const int b=line.sites/8;
            const int m=line.sites;
            const int limits[]={b,2*b,3*b,4*b,(m+3)/4,(3*m+7)/8,m/2,(m+1)/2,m};
            int d=b,z[]={b,b,b,b,b,b,b,b,b},last=-1,paid=0,neutral=0,begin=0,run=0,hits=0;
            const auto& a=line.hits;
            // Missing pieces have no matches. They count for adjacency.
            for(size_t i=0,end;i<a.size();i=end) {
                const int lap=a[i].lap;
                int p=0,q=0;
                for(end=i;end<a.size() && a[end].lap==lap;++end) {
                    if(a[end].code>0) ++p;
                    else ++q;
                }
                const int u=p-q, g=std::max(0,u-d);
                for(int j=8;j>=0;--j) {
                    check(z[j]<=d && (j==0 || j==4 || j==6 || z[j-1]<=z[j]),"debt ordering");
                    if(!z[j]) caps[j]+=std::max(0,u);
                    z[j]=std::clamp(z[j]-u,0,limits[j]);
                }
                if(d) B+=g;
                else if(g) {
                    ++n; A+=g; supply+=p; against+=q;
                    if(last<0) { check(!b,"unpaid tolerance"); seed+=g; }
                    else if(!paid) tie+=g;
                    else if(last+1==lap) next+=g;
                    else { wait+=g; balanced+=(neutral>0)*g; }
                    if(!hits++) ++streaks;
                    run+=g;
                    longest=std::max(longest,hits);
                    largest=std::max(largest,run);
                    int old=0;
                    for(size_t j=i;j<end;++j) if(a[j].code>0) {
                        int& prev=prior[a[j].code];
                        if(prev>=begin) { ++old; check(prev+1<lap,"adjacent reuse"); }
                        prev=lap;
                    }
                    reused+=old; forced+=std::max(0,old-q);
                }
                if(u) { last=lap; paid=g; neutral=0; }
                else ++neutral;
                d=std::max(0,d-u);
                if(d) { run=hits=0; begin=lap+1; }
            }
        }
        check(seed+tie+next+wait==A && supply-against==A,"level accounting");
        std::cout<<w.area<<','<<light<<','<<n<<','<<A<<','<<B<<','<<seed<<','<<tie
                 <<','<<next<<','<<wait<<','<<balanced<<','<<streaks<<','<<longest
                 <<','<<largest<<','<<supply<<','<<against<<','<<reused<<','<<forced;
        for(int v:caps) std::cout<<','<<v;
        std::cout<<'\n';
    }
};
}
int main(int argc,char** argv) {
    check(argc==2,"zero-deficit STEPS");
    const Clock limit=std::stoull(argv[1]);
    Run run;
    std::cout<<"area,sites32,at_high,A,B,seed,tie,adjacent,delayed,balanced,runs,max_length,"
                "max_gain,outward,inward,reused,forced,cap1,cap2,cap3,cap4,quarter,three_eighths,floor_half,half,full\n";
    while(run.w.time<limit) {
        if(!run.w.board[run.w.cell]) {
            if(run.start) run.close();
            run.w.step();
            run.start=run.w.time; run.first=run.w.laps;
        } else {
            check(run.w.time-run.start<1000000000,"gap too long");
            run.step();
        }
    }
    check(bool(std::cout.flush()),"write failure");
    std::cerr<<"steps="<<run.w.time<<" area="<<run.w.area<<" no_return="<<run.skipped
             <<" measured="<<run.measured<<" unfinished="<<run.w.time-run.start<<'\n';
}
