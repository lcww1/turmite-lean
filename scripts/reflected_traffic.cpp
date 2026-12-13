// Replay the measured blank discovery gaps. Count the upper contacts on
// each complete odd lap, and accumulate signed pair completions by line.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

namespace {
constexpr std::array divisors{4,8,16,32,64};
struct Span {
    int now=0,lo=0,hi=0;
    void add(int d) { now+=d; lo=std::min(lo,now); hi=std::max(hi,now); }
    int width() const { return hi-lo; }
};
struct Line {
    int sites=0;
    Span range;
    std::vector<signed char> signs;
};
struct Cost {
    int allowance=0, positive=0, negative=0, charge=0, resets=0;
    void add(const Line& line,int divisor) {
        int b=line.sites/divisor;
        int z=0,p=0,q=0,u=0,up=0,down=0;
        for(int d:line.signs) {
            z+=d;
            if(z>b) { ++p; z=b; }
            if(z< -b) { ++q; z=-b; }
            u+=d;
            if(u>b) { ++up; u=0; }
            if(u< -b) { ++down; u=0; }
        }
        check(p-q+z==line.range.now && (up-down)*(b+1)+u==line.range.now,"lost signs");
        int fee=std::max(p,q), batch=std::max(up,down)*(b+1);
        check(line.range.width()<=2*b+std::min(fee,batch),"bad range estimate");
        allowance+=b;
        positive+=p;
        negative+=q;
        charge+=fee;
        resets+=batch;
    }
};
struct Lap {
    int upper=0,lower=0,odd=0,empty=0,extra=0,peak=0,total=0;
    void close() {
        check(upper==lower,"reflected traffic mismatch");
        ++odd;
        total+=upper;
        empty+=upper==0;
        extra+=std::max(upper-1,0);
        peak=std::max(peak,upper);
        upper=lower=0;
    }
};
}

int main(int argc,char** argv) {
    check(argc==3,"reflected-traffic MEASURED_CSV ORIGIN_CSV");
    std::ifstream gaps(argv[1]),prior(argv[2]);
    std::string a,b;
    check(std::getline(gaps,a) && std::getline(prior,b),"missing input");
    std::cout<<"opening,area,sites,returns,gate_south,Q,odd_laps,upper,orphans,empty,extra,peak,row_sites,other_width,other_pairs";
    for(int j:divisors) std::cout<<",space_"<<j<<",plus_"<<j<<",minus_"<<j<<",spill_"<<j<<",reset_"<<j;
    std::cout<<'\n';
    Walker w;
    constexpr int gateLine=Walker::width+Walker::half-1;
    std::vector<unsigned char> state(w.width*w.width);
    std::vector<Line> lines(2*w.width);
    while(std::getline(gaps,a)) {
        check(bool(std::getline(prior,b)),"missing row");
        std::replace(a.begin(),a.end(),',',' ');
        std::replace(b.begin(),b.end(),',',' ');
        std::istringstream gap(a),old(b);
        Clock start,stop,clock;
        int m,s,area,sites,r,d,g,q,lo,hi,c;
        check(bool(gap>>start>>stop>>m>>s) && bool(old>>clock>>area>>sites>>r>>d>>g>>q>>lo>>hi>>c),
              "malformed input");
        check(w.time<start && start<stop && start==clock && m==area && s==sites,"window mismatch");
        w.runTo(start-1);
        check(w.board[w.cell]==0 && w.laps%2==0,"opening discovery");
        w.step();
        check(w.laps%2==0 && w.area==unsigned(m),"opening lap");
        unsigned initial=w.laps;
        std::vector<int> touched,active;
        int orphan=0,paid=0,gain=0,south=0;
        Lap lap;
        while(w.time<stop) {
            int cell=w.cell,x=w.x(),y=w.y(),odd=w.laps%2;
            unsigned char phase=w.board[cell];
            check(phase!=0,"early discovery");
            if(odd && y==0 && x && x%2==0) {
                check(w.heading==2,"upper input");
                ++lap.upper;
            }
            w.step();
            int out=w.heading;
            int key=out%2?w.half+x:w.width+w.half+y;
            auto& line=lines[key];
            auto& last=state[cell];
            if(!last) {
                if(!line.sites) active.push_back(key);
                ++line.sites;
                touched.push_back(cell);
            }
            if(key==gateLine) {
                if(x) {
                    check(out==2 && (phase&1)==odd,"lower parity");
                    lap.lower+=odd;
                    orphan+=odd && !last;
                } else south+=out==2;
            }
            if(phase%2==0) last=4+out;
            else {
                if(last==4+out) {
                    int sign=out<2?1:-1;
                    line.range.add(sign);
                    if(key==gateLine) { paid+=sign<0; gain+=sign>0; }
                    else line.signs.push_back(sign);
                }
                last=1;
            }
            if(odd && w.home()) lap.close();
        }
        check(!w.board[w.cell] && w.laps%2==0 && int(touched.size())==s && w.area==unsigned(m),
              "closing discovery");
        check(w.laps-initial==unsigned(r) && 2*lap.odd==r && lap.total==lap.odd-lap.empty+lap.extra &&
              q==paid && gain==g && south==d && q+orphan==lap.total,"traffic balance");
        auto& axis=lines[gateLine];
        check(axis.range.lo==lo && axis.range.hi==hi,"row mismatch");
        int rest=0,pairs=0;
        std::array<Cost,divisors.size()> costs{};
        for(int k:active) if(k!=gateLine) {
            auto& line=lines[k];
            rest+=line.range.width();
            pairs+=int(line.signs.size());
            for(size_t j=0;j<costs.size();++j) costs[j].add(line,divisors[j]);
        }
        check(rest+hi-lo==c,"aggregate mismatch");
        std::cout<<start<<','<<m<<','<<s<<','<<r<<','<<d<<','<<q<<','<<lap.odd<<','<<lap.total<<','
                 <<orphan<<','<<lap.empty<<','<<lap.extra<<','<<lap.peak<<','<<axis.sites<<','<<rest<<','<<pairs;
        for(size_t j=0;j<costs.size();++j) {
            auto& e=costs[j];
            check(divisors[j]*e.allowance<=s-axis.sites,"space budget");
            std::cout<<','<<e.allowance<<','<<e.positive<<','<<e.negative<<','<<e.charge<<','<<e.resets;
        }
        std::cout<<'\n';
        for(int k:active) {lines[k].sites=0; lines[k].range={}; lines[k].signs.clear();}
        for(int i:touched) state[i]=0;
    }
    check(!std::getline(prior,b) && std::cout.flush(),"table mismatch or write failure");
}
