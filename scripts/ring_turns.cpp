// Immediate returns and excursions started in the heavy origin component.
// Only gaps where U alone falls short, plus fixed comparison cases, need replay.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {
constexpr int W=Walker::width;
enum { Core=1, First=2, Second=4, Direct=8, FirstHit=16, Out=32, In=64, Complete=128 };
struct CellData {
    int count=0, slot=-1;
    unsigned flags=0;
};
struct Local {
    int cell,mask,visits=0,back=0,leave=0,enter=0,other=0,last=0,streak=0,best=0;
    bool corner() const {return mask==3 || mask==6 || mask==9 || mask==12;}
    bool bay() const {return __builtin_popcount(unsigned(mask))>=3;}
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
                    front.push_back({c+d,0});
                }
            }
        }
        for(auto& f:front) {
            for(int side=0;side<4;++side) {
                int c=f.cell+w.delta[side];
                auto& v=grid[c];
                if(v.flags==Core) f.mask|=1<<side;
                if(!v.flags && v.count && v.count<=32) {
                    v.flags=Second;
                    outer.push_back(c);
                }
            }
        }
        check(int(core.size())==r.component && int(front.size())==r.boundary &&
              int(outer.size())==r.outer,"ring mismatch");
    }
    void run(const Target& r,std::ostream& detail) {
        check(w.area<unsigned(r.area),"order");
        while(w.area<unsigned(r.area)) w.step();
        Clock a=w.time;
        check(a<r.end && r.end-a<1000000000,"gap size");
        while(w.time<r.end) {
            int c=w.cell;
            check(w.board[c]!=0,"early discovery");
            if(!grid[c].count++) touched.push_back(c);
            path.push_back(c);
            w.step();
        }
        check(!w.board[w.cell],"wrong end");
        classify(r);
        int n=int(path.size()),depart=0,instant=0,lateral=0,deep=0,foreign=0,unfinished=0;
        int away=-1,hit=-1,far=-1,edges=0,direct=0;
        int light=0;
        for(int c:touched) light+=grid[c].count<=32;
        check(light==r.sites32,"light area");
        for(int i=0;i<n;++i) {
            int c=path[i];
            auto& v=grid[c];
            unsigned prev=i?grid[path[i-1]].flags:0;
            unsigned next=i+1<n?grid[path[i+1]].flags:0;
            if(v.flags==First && i && i+1<n) {
                auto& f=front[v.slot];
                ++f.visits;
                bool from=prev==Core,to=next==Core;
                f.back+=from&&to; f.leave+=from&&!to; f.enter+=!from&&to; f.other+=!from&&!to;
                f.streak=from&&to?f.streak+1:0;
                f.best=std::max(f.best,f.streak);
                if(from && to) f.last=i;
            }
            if(v.flags&Second) {
                if(prev==First) {v.flags|=Out; ++edges;}
                if(next==First) v.flags|=In;
            }
            if(v.flags==Core) {
                if(away>=0) {
                    if(hit>=0) {
                        ++deep;
                        grid[path[hit]].flags|=Complete;
                    } else if(far>=0) ++foreign;
                    else if(i==away+1) ++instant;
                    else ++lateral;
                }
                away=hit=far=-1;
                continue;
            }
            if(prev==Core) {
                check(v.flags==First,"nonboundary exit");
                ++depart;
                away=i;
            }
            if(away<0) continue;
            if(v.count>32 && far<0) far=i;
            if((v.flags&Second) && hit<0) {
                hit=i;
                if(far<0) {
                    check(prev==First,"first exit");
                    v.flags|=FirstHit;
                    if(i==away+1) {v.flags|=Direct; ++direct;}
                }
            }
        }
        unfinished=away>=0;
        check(depart==instant+lateral+deep+foreign+unfinished,"episode split");
        int b=0,corners=0,cornerVisits=0,concave=0,bays=0,bayVisits=0,bayBack=0;
        int cross=0,idle=0,peak=0,longest=0,firstVisits=0,otherShort=0;
        for(auto f:front) {
            b+=f.back; firstVisits+=f.visits;
            if(f.corner()) {
                ++corners; cornerVisits+=f.visits; concave+=f.back;
                cross+=f.leave+f.enter; idle+=f.other;
                peak=std::max(peak,f.best);
                check(f.best<=2 && std::abs(f.back+f.other-f.leave-f.enter)<=2,"corner cycle");
            } else if(f.bay()) {
                ++bays; bayVisits+=f.visits; bayBack+=f.back;
            } else otherShort+=f.back;
            longest=std::max(longest,f.best);
            if(r.area==3830724 || r.area==1166318 || r.area==2398142)
                detail<<r.area<<','<<f.cell%W-w.half<<','<<f.cell/W-w.half<<','<<f.mask<<','
                      <<f.visits<<','<<f.back<<','<<f.leave<<','<<f.enter<<','<<f.other<<','
                      <<f.best<<','<<(f.last?a+f.last:0)<<'\n';
        }
        check(!otherShort && instant==b,"short count");
        int ds=0,fs=0,os=0,is=0,any=0,cs=0;
        for(int c:outer) {
            auto v=grid[c].flags;
            ds+=bool(v&Direct); fs+=bool(v&FirstHit); os+=bool(v&Out);
            is+=bool(v&In); any+=bool(v&(Out|In)); cs+=bool(v&Complete);
        }
        std::cout<<r.area<<','<<a<<','<<r.end<<','<<r.h<<','<<r.whole<<','<<front.size()
                 <<','<<outer.size()<<','<<depart<<','<<instant<<','<<lateral<<','<<deep
                 <<','<<foreign<<','<<unfinished<<','<<direct<<','<<edges<<','<<ds<<','<<fs
                 <<','<<cs<<','<<os<<','<<is<<','<<any<<','<<firstVisits<<','<<corners
                 <<','<<cornerVisits<<','<<concave<<','<<cross<<','<<idle<<','<<peak
                 <<','<<bays<<','<<bayVisits<<','<<bayBack<<','<<longest<<'\n';
        for(int c:touched) grid[c]=CellData{};
        path.clear(); core.clear(); touched.clear(); front.clear(); outer.clear();
    }
};
}
int main(int argc,char** argv) {
    check(argc==3,"ring_turns HEAVY_CSV SITES_CSV");
    std::ifstream input(argv[1]);
    std::ofstream detail;
    detail.exceptions(std::ios::failbit|std::ios::badbit);
    detail.open(argv[2]);
    detail<<"area,x,y,mask,visits,back,leave,enter,other,streak,last\n";
    std::string line;
    check(bool(std::getline(input,line)) && line.find("area,closing,sites32,H,")==0,"header");
    Study s;
    std::cout<<"area,opening,closing,H,U,B,outer,depart,instant,lateral,deep,foreign,unfinished,"
        "direct,edges,direct_sites,first_sites,complete_sites,out_sites,in_sites,either_sites,"
        "visits,corners,corner_visits,corner_back,through,idle,corner_streak,bays,bay_visits,"
        "bay_back,streak\n";
    int n=0;
    while(std::getline(input,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        Target r; int skip;
        check(bool(in>>r.area>>r.end>>r.sites32>>r.h>>skip>>skip>>skip>>skip>>skip>>skip
                     >>skip>>r.whole>>r.origin>>r.component>>r.boundary>>skip>>r.outer),"row");
        if(r.h*r.h<=r.whole && !r.control()) continue;
        s.run(r,detail);
        ++n;
    }
    check(input.eof() && bool(std::cout.flush()),"I/O");
    detail.close();
    std::cerr<<"selected="<<n<<" last_step="<<s.w.time<<'\n';
}
