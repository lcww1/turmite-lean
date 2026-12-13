// Signed line overflow and distance from (0,-1). The rightward sign wins
// the tie at x=0 and the line of vertical exits at y=-1 is excluded.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {
struct Close { int stamp, sign; };
struct Line {
    int sites=0,raw=0;
    std::vector<Close> pairs;
};
int distance(const Walker& w) { return std::abs(w.x())+std::abs(w.y()+1); }
}

int main(int argc,char**argv) {
    check(argc==3,"measure-overflow MEASURED_CSV TRAFFIC_CSV");
    std::ifstream gaps(argv[1]),traffic(argv[2]);
    std::string a,b;
    check(std::getline(gaps,a) && std::getline(traffic,b),"missing inputs");
    std::cout<<"opening,area,sites,returns,gate_south,E,space,start_dist,end_dist,east0,row_reads,"
                "tail,held,inward,outward,opposed,tail_abs,held_negative,largest_quiet_line,"
                "largest_quiet_all,quiet_groups,outer_lines,all_lines\n";
    Walker w;
    constexpr int row=Walker::width+Walker::half-1;
    std::vector<unsigned char> seen(w.width*w.width);
    std::vector<Line> lines(2*w.width);
    while(std::getline(gaps,a)) {
        check(bool(std::getline(traffic,b)),"missing traffic");
        std::replace(a.begin(),a.end(),',',' ');
        std::replace(b.begin(),b.end(),',',' ');
        std::istringstream gap(a),prior(b);
        Clock start,stop;
        int m,s;
        std::array<Clock,40> old{};
        check(bool(gap>>start>>stop>>m>>s),"bad interval");
        for(auto& x:old) check(bool(prior>>x),"bad traffic");
        check(start==old[0] && Clock(m)==old[1] && Clock(s)==old[2] &&
              start>w.time && start<stop,"wrong gap");
        w.runTo(start-1);
        check(!w.board[w.cell],"opening discovery");
        w.step();
        const int rho=distance(w);
        unsigned initial=w.laps;
        std::vector<int> touched,active;
        int east=0,vertical=0,d=0;
        while(w.time<stop) {
            int i=w.cell,x=w.x(),y=w.y();
            const auto phase=w.board[i];
            check(phase!=0,"early discovery");
            w.step();
            int dir=w.heading;
            int k=dir%2?w.half+x:w.width+w.half+y;
            auto& line=lines[k];
            if(!seen[i]) {
                touched.push_back(i);
                if(!line.sites) active.push_back(k);
                ++line.sites;
            }
            if(k==row) {
                ++vertical;
                d+=x==0 && dir==2;
            }
            east+=!x && dir==1;
            int sign=(dir<2 ? 1:-1)*((dir%2?x<=0:y< -1)?1:-1);
            line.raw+=sign;
            if(phase%2==0) seen[i]=4+dir;
            else {
                if(seen[i]==4+dir && k!=row) {
                    check(seen[w.cell]!=0,"overflow target not yet touched");
                    line.pairs.push_back({int(touched.size()),sign});
                }
                seen[i]=1;
            }
        }
        int r=int(w.laps-initial);
        check(!w.board[w.cell] && int(w.area)==m && int(touched.size())==s &&
              Clock(r)==old[3] && Clock(d)==old[4],"wrong discoveries or returns");
        int E=0,J=0,T=0,Z=0,I=0,O=0,D=0,raw=0,absolute=0,negative=0;
        int longest=0,busiest=0,groups=0,outer=0,all=0;
        std::vector<int> counts(s+1);
        for(int k:active) if(k!=row) {
            auto& l=lines[k];
            int bnd=l.sites/8,z=0,p=0,q=0,score=0,stamp=0,prev=0,run=0;
            for(auto [u,sign]:l.pairs) {
                score+=sign;
                z+=sign;
                if(std::abs(z)<=bnd) continue;
                z-=sign;
                if(sign>0) ++p; else ++q;
                if(prev!=sign || stamp!=u) run=0;
                stamp=u;
                prev=sign;
                longest=std::max(longest,++run);
                if(!counts[u]) ++groups;
                busiest=std::max(busiest,++counts[u]);
            }
            check(z+p-q==score,"line balance");
            raw+=l.raw;
            I+=p; O+=q; D+=std::max(0,q-p);
            E+=std::max(p,q);
            J+=bnd;
            Z+=z;
            negative+=std::max(0,-z);
            T+=l.raw-2*score;
            absolute+=std::abs(l.raw-2*score);
            outer+=q>0;
            ++all;
        }
        const int end=distance(w);
        check(Clock(E)==old[23] && Clock(J)==old[20] && Clock(I+O)==old[21]+old[22],"overflow mismatch");
        check(raw==2*east+vertical+rho-end && 2*E==raw-T-2*Z+2*O+2*D,"radial identity");
        std::cout<<start<<','<<m<<','<<s<<','<<r<<','<<d<<','<<E<<','<<J<<','<<rho<<','<<end
                 <<','<<east<<','<<vertical<<','<<T<<','<<Z<<','<<I<<','<<O<<','<<D<<','<<absolute
                 <<','<<negative<<','<<longest<<','<<busiest<<','<<groups<<','<<outer<<','<<all<<'\n';
        for(int k:active) {
            lines[k].sites=lines[k].raw=0;
            lines[k].pairs.clear();
        }
        for(int i:touched) seen[i]=0;
    }
    check(!std::getline(traffic,b) && std::cout.flush(),"wrong length or write failure");
}
