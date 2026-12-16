// Record the joint rotor state on every interior first-ring edge crossing.
// Reuse the guarded blank walker and the heavy census window selection.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {
constexpr int W=Walker::width;
enum { Core=1, First=2, Second=4, Direct=8, Leg=16, Both=32, Forced=64, Grid=128 };
struct CellData {
    int count=0, slot=-1;
    unsigned flags=0;
};
struct Local { int cell,reads=0; };
struct Edge {
    int size=0,hist[4]={},last=-1,same=0,flip=0,single=0,legs=0,lastLeg=-1;
    int repeats=0,reverse=0,run=0,peak=0;
    int foldRun=0,maxFold=0,covered=0;
};
struct Target {
    int area,h,sites32,whole,origin,component,boundary,outer;
    Clock end;
    bool control() const {
        switch(area) {
        case 298634: case 368482: case 1166318: case 1434966: case 1802580:
        case 2398142: case 2538664: case 3355638: case 3830724: case 3890988: return true;
        default: return false;
        }
    }
};
struct Study {
    Walker w;
    std::vector<CellData> grid=std::vector<CellData>(W*W);
    std::vector<unsigned char> phases;
    std::vector<int> path,core,touched,outer;
    std::vector<Local> front;

    void classify(const Target& r) {
        auto& center=grid[w.origin];
        check(center.count==r.origin && center.count>32,"origin");
        core.push_back(w.origin);
        center.flags=Core;
        for(size_t i=0;i<core.size();++i) {
            int c=core[i];
            for(int d:w.delta) {
                auto& v=grid[c+d];
                if(!v.count || v.flags) continue;
                if(v.count>32) {
                    v.flags=Core;
                    core.push_back(c+d);
                } else {
                    v.flags=First;
                    v.slot=int(front.size());
                    front.push_back({c+d});
                }
            }
        }
        for(auto& f:front) {
            for(int side=0;side<4;++side) {
                int c=f.cell+w.delta[side];
                auto& v=grid[c];
                if(!v.flags && v.count && v.count<=32) {
                    v.flags=Second;
                    outer.push_back(c);
                }
            }
        }
        check(int(core.size())==r.component && int(front.size())==r.boundary &&
              int(outer.size())==r.outer,"ring mismatch");
    }
    void run(const Target& r,std::ostream& detail,std::ostream& axis) {
        check(w.area<unsigned(r.area),"order");
        while(w.area<unsigned(r.area)) w.step();
        Clock a=w.time;
        check(a<r.end && r.end-a<1000000000,"gap size");
        while(w.time<r.end) {
            int c=w.cell;
            check(w.board[c]!=0,"early discovery");
            if(!grid[c].count++) touched.push_back(c);
            path.push_back(c); phases.push_back(w.board[c]&3);
            w.step();
        }
        check(!w.board[w.cell],"wrong end");
        classify(r);
        const int n=int(path.size());
        std::vector<Edge> edges(4*front.size());
        int prev=-1,stop=n,legs=0,completed=0;
        std::vector<int> homes;
        for(int i=0;i<n;++i) if(grid[path[i]].flags==Core) homes.push_back(i);
        check(!homes.empty(),"core");
        int lastCore=homes.back(),firstCore=homes.front();
        for(int i=0;i<n;++i) {
            auto& v=grid[path[i]];
            if(v.flags==Core) {prev=i; continue;}
            if(v.flags!=First) continue;
            int reads=front[v.slot].reads++;
            if(i && i+1<n) {
                if((grid[path[i-1]].flags==Core && (grid[path[i+1]].flags&Second)) ||
                   ((grid[path[i-1]].flags&Second) && grid[path[i+1]].flags==Core)) {
                    if(i>firstCore && i<lastCore) {
                        grid[path[i+(grid[path[i-1]].flags==Core?1:-1)]].flags|=Direct;
                    }
                }
            }
            if(!i || i+2>=n || grid[path[i+1]].flags!=First) continue;
            int d=0;
            while(d<4 && path[i]+w.delta[d]!=path[i+1]) ++d;
            check(d<4,"edge");
            int u=phases[i],v2=phases[i+1],code=2*(u>>1)+(v2>>1);
            int pl=w.delta[(d+3)%4],pr=w.delta[(d+1)%4];
            check(path[i-1]==path[i]+(u<2?pl:pr) && path[i+2]==path[i+1]+(v2<2?pl:pr),
                  "ports");
            auto& e=edges[4*v.slot+d];
            if(e.last>=0) {
                int change=code^e.last;
                e.same+=change==0; e.flip+=change==3; e.single+=change==1 || change==2;
            }
            e.last=code; ++e.size; ++e.hist[code];
            e.foldRun=(code==0 || code==3)?e.foldRun+1:0;
            e.maxFold=std::max(e.maxFold,e.foldRun);
            if(prev>=0 && i<lastCore) {
                int yreads=front[grid[path[i+1]].slot].reads;
                for(int u0=0;u0<2;++u0) for(int v0=0;v0<2;++v0)
                    e.covered|=1<<(((u0+32-reads)%4)*4+(v0+32-yreads)%4);
            }
            auto& b=grid[path[i-1]];
            auto& f=grid[path[i+2]];
            int sign=0;
            if(b.flags==Core && (f.flags&Second)) sign=1;
            if(f.flags==Core && (b.flags&Second)) sign=-1;
            if(sign) {
                ++legs;
                check(code==1 || code==2,"folded leg");
                if(e.lastLeg>=0) {
                    e.repeats+=code==e.lastLeg;
                    e.reverse+=code!=e.lastLeg;
                }
                e.run=code==e.lastLeg?e.run+1:1;
                e.peak=std::max(e.peak,e.run);
                e.lastLeg=code; ++e.legs;
                if(prev>=0 && i<lastCore) {
                    ++completed;
                    (sign==1?f:b).flags|=Leg;
                }
            }
            if(r.area==3830724 || r.area==1166318 || r.area==2398142) {
                if(i>=lastCore) stop=n;
                else if(stop<=i || stop==n) stop=*std::upper_bound(homes.begin(),homes.end(),i);
                detail<<r.area<<','<<a+i<<','<<path[i]%W-w.half<<','<<path[i]/W-w.half
                      <<','<<d<<','<<reads<<','<<front[grid[path[i+1]].slot].reads<<','
                      <<u<<','<<v2<<','<<sign<<','<<(prev<0?0:a+prev)<<','<<(stop==n?0:a+stop)<<'\n';
            }
        }
        int used=0,visits=0,same=0,flip=0,single=0,both=0,busy=0,repeat=0,reverse=0,peak=0;
        int open=0,two=0,dual=0,one=0,miss=0,balanced=0,straight=0,duplex=0;
        int forced=0,upper=0,dualVisits=0,dualLegs=0;
        int mirrors=0,mirrorUses=0,full=0,locked=0,offMax=0,mx=0,my=0,md=0,offRun=0;
        int noUse=0,axisMiss=0,otherMiss=0,maxMiss=0,maxOne=0,fullTwo=0;
        for(auto& x:front) {
            int c=x.cell;
            check(x.reads==grid[c].count && x.reads<=32,"reads");
            for(int d=0;d<4;++d) {
                int y=c+w.delta[d];
                if(grid[y].flags!=First || (d%2)==((c%W+c/W)%2)) continue;
                auto& e=edges[4*grid[c].slot+d];
                int l=w.delta[(d+3)%4],rgt=-l;
                auto target=[&](int h) {
                    int b=c+h,f=y-h;
                    if(grid[b].flags==Core && (grid[f].flags&Second)) return f;
                    if(grid[f].flags==Core && (grid[b].flags&Second)) return b;
                    return 0;
                };
                int t1=target(l),t2=target(rgt);
                bool mirror=d==2 && c/W==w.half;
                bool all=e.covered==65535;
                if(e.size && mirror) {
                    ++mirrors;
                    mirrorUses+=e.size;
                    check(!e.hist[1] && !e.hist[2] && !all,"mirror lock");
                }
                if(e.size && !mirror) {
                    offRun=std::max(offRun,e.maxFold);
                    if(!e.hist[1] && !e.hist[2]) {
                        ++locked;
                        if(e.size>offMax) {offMax=e.size; mx=c%W-w.half; my=c/W-w.half; md=d;}
                    }
                }
                if(all) {
                    ++full;
                    if(t1) grid[t1].flags|=Grid;
                    if(t2) grid[t2].flags|=Grid;
                }
                if(t1 || t2) {
                    ++open;
                    if(t1 && t2) {
                        ++two;
                        fullTwo+=all;
                        if(!e.size) ++noUse;
                        else if(mirror) ++axisMiss;
                        else if(!e.legs) {++otherMiss; maxMiss=std::max(maxMiss,e.size);}
                        if(bool(e.hist[1])!=bool(e.hist[2])) maxOne=std::max(maxOne,e.size);
                        dualVisits+=e.size; dualLegs+=e.legs;
                        both+=e.hist[1] && e.hist[2];
                        one+=bool(e.hist[1])!=bool(e.hist[2]);
                        miss+=!e.legs;
                        straight+=(grid[c+l].flags==Core)!=(grid[c-l].flags==Core);
                        duplex+=e.hist[1]>=2 && e.hist[2]>=2;
                        if(e.hist[1] && e.hist[2]) {
                            grid[t1].flags|=Both; grid[t2].flags|=Both;
                        }
                    }
                    int diff=e.hist[1]-e.hist[2];
                    balanced+=diff==0;
                    if(t1 && diff>0) {forced+=diff; grid[t1].flags|=Forced;}
                    if(t2 && diff<0) {forced-=diff; grid[t2].flags|=Forced;}
                    if(t1) upper+=std::min(e.hist[0]+e.hist[1],e.hist[1]+e.hist[3]);
                    if(t2) upper+=std::min(e.hist[2]+e.hist[3],e.hist[0]+e.hist[2]);
                }
                check(e.legs==(t1?e.hist[1]:0)+(t2?e.hist[2]:0),"leg totals");
                if(!e.size) continue;
                ++used; visits+=e.size; same+=e.same; flip+=e.flip; single+=e.single;
                busy+=e.legs>0; repeat+=e.repeats; reverse+=e.reverse;
                peak=std::max(peak,e.peak);
                if(t1 && t2 && e.legs) ++dual;
            }
        }
        int shortSites=0,direct=0,mid=0,pair=0,necessary=0,gridSites=0,combined=0;
        for(int c:outer) {
            int v=grid[c].flags;
            check(!(v&Grid) || (v&Leg),"grid without crossing");
            gridSites+=bool(v&Grid);
            combined+=bool(v&(Grid|Direct));
            shortSites+=(v&(Direct|Leg))!=0; direct+=bool(v&Direct); mid+=bool(v&Leg);
            pair+=bool(v&Both); necessary+=bool(v&Forced);
        }
        check(used+same+flip+single==visits && busy+repeat+reverse==legs &&
              dual==both+one && two==dual+miss && forced<=legs && legs<=upper,"balance");
        std::cout<<r.area<<','<<a<<','<<w.time<<','<<r.h<<','<<r.whole<<','<<front.size()
                 <<','<<outer.size()<<','<<used<<','<<visits<<','<<same<<','<<flip<<','<<single
                 <<','<<open<<','<<two<<','<<straight<<','<<both<<','<<one<<','<<miss<<','<<duplex
                 <<','<<dualVisits<<','<<dualLegs<<','<<busy<<','<<legs<<','<<completed
                 <<','<<repeat<<','<<reverse<<','<<peak<<','<<forced<<','<<upper<<','<<balanced
                 <<','<<direct<<','<<mid<<','<<shortSites<<','<<pair<<','<<necessary<<'\n';
        check(noUse+axisMiss+otherMiss==miss && fullTwo<=both,"misses");
        axis<<r.area<<','<<mirrors<<','<<mirrorUses<<','<<full<<','<<locked<<','<<offMax<<','
            <<mx<<','<<my<<','<<md<<','<<offRun<<','<<noUse<<','<<axisMiss<<','<<otherMiss
            <<','<<maxMiss<<','<<maxOne<<','<<fullTwo<<','<<gridSites<<','<<combined<<'\n';
        for(int c:touched) grid[c]=CellData{};
        path.clear(); phases.clear(); core.clear(); touched.clear(); front.clear(); outer.clear();
    }
};
}
int main(int argc,char** argv) {
    check(argc==4,"rotor_sync HEAVY_CSV EDGES_CSV AXIS_CSV");
    std::ifstream input(argv[1]);
    std::ofstream axis;
    axis.exceptions(std::ios::failbit|std::ios::badbit);
    axis.open(argv[3]);
    axis<<"area,mirror,mirror_uses,full,locked_off,off_max,x,y,d,off_run,unused,axis_miss,"
          "off_miss,max_miss,max_one,full_two,grid_sites,combined\n";
    std::ofstream detail;
    detail.exceptions(std::ios::failbit|std::ios::badbit);
    detail.open(argv[2]);
    detail<<"area,clock,x,y,d,vx,vy,px,py,leg,start,stop\n";
    std::string line;
    check(bool(std::getline(input,line)) && line.find("area,closing,sites32,H,")==0,"header");
    Study s;
    std::cout<<"area,opening,closing,H,U,B,outer,used,visits,same,flip,single,open,two,straight,"
        "both,one,miss,duplex,dual_visits,dual_legs,busy,legs,complete,repeat,reverse,peak,"
        "forced,upper,balanced,direct,middle,short_sites,pair_sites,forced_sites\n";
    int n=0;
    while(std::getline(input,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        Target r; int skip;
        check(bool(in>>r.area>>r.end>>r.sites32>>r.h>>skip>>skip>>skip>>skip>>skip>>skip
                     >>skip>>r.whole>>r.origin>>r.component>>r.boundary>>skip>>r.outer),"row");
        if(r.h*r.h<=r.whole && !r.control()) continue;
        s.run(r,detail,axis);
        ++n;
    }
    check(input.eof() && bool(std::cout.flush()),"I/O");
    detail.close(); axis.close();
    std::cerr<<"selected="<<n<<" last_step="<<s.w.time<<'\n';
}
