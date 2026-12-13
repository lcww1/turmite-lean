// Blank LLRR, with true phases. Inspect every completed gap that
// contains a return. One clock per active coordinate cut records the
// next crossing back, even when other excursions are nested inside it.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>

namespace {
constexpr int H=Walker::half,W=Walker::width;
constexpr std::array limits{4,8,16,32,64,128,0}; // 0 means no visit limit
struct Hit {
    int cell,step,stamp,finish,added;
    bool out;
    int landing,back;
};
struct Line {
    int sites=0,score=0,retained=0,launches=0,overflow=0,peak=0;
};
struct Shell {
    std::array<int,limits.size()> mass{};
    int demand=0;
};
int radius(int c) { return std::abs(c%W-H)+std::abs(c/W-H+1); }
int lineKey(int c) {
    return ((c%W+c/W)&1) ? W+c/W : c%W;
}
struct Scan {
    Walker w;
    std::ofstream examples;
    std::vector<unsigned> state=std::vector<unsigned>(W*W);
    std::vector<unsigned> used=std::vector<unsigned>(W*W);
    std::vector<int> cells,active;
    std::vector<Hit> hits;
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> pending=std::vector<int>(2*W,-1);
    Clock begin=0;
    unsigned initial=0,noReturn=0,measured=0;
    void process() {
        int c=w.cell;
        auto phase=w.board[c];
        w.step();
        const int x=c%W-H,y=c/W-H;
        int d=w.heading,k=d%2?H+x:W+H+y;
        auto& slot=state[c];
        if(!slot) {
            cells.push_back(c);
            if(!lines[k].sites++) active.push_back(k);
        }
        int cut=k-(d>=2);
        int j=int(w.time-begin-1),stamp=int(cells.size());
        if(pending[cut]>=0) {
            auto& v=hits[pending[cut]];
            v.finish=j;
            v.back=c;
            v.added=stamp-v.stamp;
            check(v.finish>=v.step+2 && v.added>=0,"impossible closing");
            pending[cut]=-1;
        }
        bool out=d%2 ? (d==1 ? x>0 : x<=0) : (d==0 ? y>=0 : y< -1);
        if(out) ++lines[k].launches;
        if((phase&1) && (slot&7)==4u+d && k!=W+H-1) {
            if(out) {
                check(state[w.cell]!=0 && radius(w.cell)==radius(c)+1,"bad outward launch");
                pending[cut]=int(hits.size());
            }
            hits.push_back({c,j,stamp,-1,-1,out,w.cell,-1});
        }
        slot=(slot&~7u)+8+((phase&1)?1:4+d);
    }
    void close() {
        const unsigned r=w.laps-initial;
        if(!r) {
            ++noReturn;
            check(hits.empty(),"pair without crossing a lap boundary");
        } else {
            ++measured;
            measure(r);
        }
        for(int c:cells) state[c]=used[c]=0;
        for(int k:active) {
            lines[k]={};
            pending[k]=pending[k-1]=-1;
        }
        cells.clear(); active.clear(); hits.clear();
    }
    void measure(unsigned r) {
        int O=0,distinct=0,peak=0,zero=0,closed=0,old=0,shallow=0,repeated=0;
        int hot=0,hotRuns=0,maxRadius=0,atOrigin=0;
        const Hit* shortTrip=nullptr;
        int best=0;
        for(const auto& e:hits) {
            auto& l=lines[lineKey(e.cell)];
            int sign=e.out?1:-1,b=l.sites/8;
            l.score+=sign;
            l.peak=std::max(l.peak,l.score);
            l.retained=std::max(-b,l.retained+sign);
            if(l.retained<=b) continue;
            l.retained=b;
            check(e.out,"not outward");
            ++O; ++l.overflow;
            auto& f=used[e.cell];
            distinct+=f==0;
            peak=std::max(peak,int(++f));
            maxRadius=std::max(maxRadius,radius(e.cell)+1);
            zero+=e.cell%W==H && lineKey(e.cell)==H;
            atOrigin+=e.cell==Walker::origin;
            hot+=(state[e.cell]>>3)>64;
            if(e.finish>=0) {
                ++closed;
                old+=e.added==0;
                shallow+=e.finish-e.step==2;
                repeated+=e.added==0 && e.finish-e.step==2;
                hotRuns+=e.added>=64;
                if(examples.is_open() && !e.added && e.finish-e.step==2) {
                    int score=int(std::min(state[e.landing],state[e.back])>>3);
                    if(score>best) { shortTrip=&e; best=score; }
                }
            }
        }
        int eligible=0,initialPeak=0,activeLines=0,starts=0;
        for(int k:active) {
            const auto& l=lines[k];
            if(!l.overflow) continue;
            int b=l.sites/8;
            check(l.launches>=2*(b+l.overflow),"launch capacity");
            starts+=l.launches;
            eligible+=l.sites;
            ++activeLines;
            initialPeak+=std::max(0,l.peak-b);
        }
        std::vector<Shell> shells(maxRadius+1);
        for(int c:cells) {
            int visits=int(state[c]>>3);
            int z=std::min(maxRadius,radius(c));
            for(size_t i=0;i<limits.size();++i)
                if(!limits[i] || visits<=limits[i]) ++shells[z].mass[i];
            if(used[c]) shells[radius(c)+1].demand+=int(used[c]);
        }
        std::array<int,limits.size()> mass{},quota;
        quota.fill(O ? int(cells.size()):0);
        int demand=0;
        for(int j=maxRadius;j>=1;--j) {
            demand+=shells[j].demand;
            for(size_t i=0;i<limits.size();++i) {
                mass[i]+=shells[j].mass[i];
                quota[i]=std::min(quota[i],mass[i]/demand);
            }
        }
        check(demand==O && initialPeak<=O,"totals");
        if(shortTrip) {
            examples<<w.area<<','<<begin+shortTrip->step;
            for(int c:{shortTrip->cell,shortTrip->landing,shortTrip->back})
                examples<<','<<c%W-H<<','<<c/W-H<<','<<(state[c]>>3);
            int outer=0;
            for(int c:cells) outer+=radius(c)>=maxRadius;
            examples<<','<<maxRadius<<','<<shells[maxRadius].demand<<','<<outer<<'\n';
        }
        std::cout<<begin<<','<<w.time<<','<<w.area<<','<<cells.size()<<','<<r<<','<<O<<','
                 <<distinct<<','<<peak<<','<<zero<<','<<atOrigin<<','<<hot<<','<<closed<<','
                 <<old<<','<<shallow<<','<<repeated<<','<<hotRuns<<','<<activeLines<<','
                 <<eligible<<','<<starts<<','<<initialPeak<<','<<maxRadius;
        for(int q:quota) std::cout<<','<<q;
        std::cout<<'\n';
    }
};
} // namespace

int main(int argc,char**argv) {
    check(argc==2 || argc==3,"outward-excursions STEPS [EXAMPLES.csv]");
    auto limit=std::stoull(argv[1]);
    std::cout<<"opening,closing,area,sites,returns,O,sources,max_source,column0,origin,over64,"
                "closed,no_new,two_steps,two_old,added64,active_lines,line_sites,launches,"
                "initial_peak,max_radius,q4,q8,q16,q32,q64,q128,qall\n";
    Scan scan;
    if(argc==3) {
        scan.examples.exceptions(std::ios::badbit|std::ios::failbit);
        scan.examples.open(argv[2]);
        scan.examples<<"area,launch,x,y,uses,x1,y1,uses1,x2,y2,uses2,radius,at_radius,outer_sites\n";
    }
    while(scan.w.time<limit) {
        if(!scan.w.board[scan.w.cell]) {
            if(scan.begin) scan.close();
            scan.w.step();
            scan.begin=scan.w.time;
            scan.initial=scan.w.laps;
        } else {
            check(scan.w.time-scan.begin<std::numeric_limits<int>::max(),"gap too long");
            scan.process();
        }
    }
    if(argc==3) scan.examples.close();
    check(bool(std::cout.flush()),"write failure");
    std::cerr<<"steps="<<scan.w.time<<" area="<<scan.w.area<<" no_return="<<scan.noReturn
             <<" measured="<<scan.measured<<" unfinished="<<scan.w.time-scan.begin<<'\n';
}
