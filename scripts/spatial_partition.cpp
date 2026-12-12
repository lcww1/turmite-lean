// Recheck the nine large gaps where the unshifted 16-slot partition failed.
// Use only the observed turns to recover pair alignment. Minimize the range
// sum over arbitrary disjoint intervals of up to w slots on each line.
#include "alignment_walker.hpp"
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

struct Score {
    int current=0, lo=0, hi=0;
    void add(int sign) {
        current+=sign;
        lo=std::min(lo,current);
        hi=std::max(hi,current);
    }
    int range() const { return hi-lo; }
};

// Evaluate both children at the first high and first low of their parent.
struct Merge {
    Score left, right, joint;
    int leftHigh=0, leftLow=0;
    void add(bool first, int sign) {
        (first ? left : right).add(sign);
        if (joint.current+sign>joint.hi) leftHigh=left.current;
        if (joint.current+sign<joint.lo) leftLow=left.current;
        joint.add(sign);
    }
    int opposition() const {
        int a=leftHigh-leftLow, b=joint.range()-a;
        return std::abs(a)+std::abs(b)-joint.range();
    }
    int timing() const {
        return left.range()+right.range()-joint.range()-opposition();
    }
};

struct Event {
    int slot, sign;
};

constexpr int maxWidth=16;
using Costs=std::array<int,maxWidth+1>;

struct Total {
    Costs best{};
    int whole=0, fixed=0, centralOnly=0, centred=0, opposed=0, timing=0;
    void add(const std::vector<Event>& line) {
        if (line.empty()) return;
        int low=Walker::width, high=-1;
        for (auto e:line) {
            low=std::min(low,e.slot);
            high=std::max(high,e.slot);
        }
        const int n=high-low+1;
        // windows[j][w] covers the w slots ending immediately before low+j.
        std::vector<std::array<Score,maxWidth+1>> windows(n+1);
        std::vector<Score> blocks(n/16+2);
        std::vector<Merge> wide(n/32+2);
        Score combined, middle;
        for (auto e:line) {
            combined.add(e.sign);
            blocks[e.slot/16-low/16].add(e.sign);
            wide[(e.slot+16)/32-(low+16)/32].add((e.slot+16)%32<16,e.sign);
            if (e.slot>=Walker::half/2-16 && e.slot<Walker::half/2+16)
                middle.add(e.sign);
            int u=e.slot-low;
            for (int j=u+1; j<=std::min(n,u+maxWidth); ++j)
                for (int w=j-u; w<=std::min(j,maxWidth); ++w)
                    windows[j][w].add(e.sign);
        }
        whole+=combined.range();
        centralOnly+=middle.range();
        for (int j=0;j<int(blocks.size());++j) {
            int offset=(j+low/16)*16-Walker::half/2;
            fixed+=blocks[j].range();
            if (offset!=-16 && offset!=0) centralOnly+=blocks[j].range();
        }
        for (const auto& v:wide) {
            centred+=v.joint.range();
            opposed+=v.opposition();
            timing+=v.timing();
            check(v.opposition()>=0 && v.timing()>=0,"negative merge saving");
        }
        check(centred+opposed+timing==fixed,"merge identity");
        for (int limit=1;limit<=maxWidth;++limit) {
            std::vector<int> dp(n+1);
            for (int j=1;j<=n;++j) {
                dp[j]=dp[j-1]+windows[j][1].range();
                for (int w=2;w<=std::min(j,limit);++w)
                    dp[j]=std::min(dp[j],dp[j-w]+windows[j][w].range());
            }
            check(combined.range()<=dp[n],"partition below whole line");
            best[limit]+=dp[n];
        }
    }
};

// Complete the 15-slot test for rows without a previous certificate.
// A single centred grid suffices whenever this test passes.
static void centred15(Clock opening, int area, int sites, int expected,
                      const std::vector<std::vector<Event>>& lines) {
    int original=0, total=0;
    for (const auto& line:lines) {
        if (line.empty()) continue;
        Score joint;
        std::array<Score,Walker::width/2/15+2> groups{};
        for (auto e:line) {
            joint.add(e.sign);
            // Slot zero on the signed lattice is Walker::half/2 in the array.
            constexpr int shift=7+15-(Walker::half/2)%15;
            groups[(e.slot+shift)/15].add(e.sign);
        }
        original+=joint.range();
        for (const auto& g:groups) total+=g.range();
    }
    check(original==expected && original<=total,"centred replay disagreement");
    std::cout<<opening<<','<<area<<','<<2*(area-sites)<<','<<original<<','<<total<<'\n';
}

int main(int argc,char** argv) {
    bool fill=argc==4 && std::string(argv[3])=="--remaining-15";
    check(argc==3 || fill,"spatial-partition MEASURED_CSV SPATIAL_CSV [--remaining-15]");
    std::ifstream gaps(argv[1]), census(argv[2]);
    std::string a,b;
    check(bool(std::getline(gaps,a)) && bool(std::getline(census,b)),"missing CSV");
    Walker w;
    std::vector<int> previous(Walker::width*Walker::width,-1);
    if (fill) std::cout<<"opening,area,allowance,C,w15_7\n";
    else {
        std::cout<<"opening,area,allowance,C,w16_0,central_merge,w32_16";
        for(int i=1;i<=maxWidth;++i) std::cout<<",optimal_"<<i;
        std::cout<<",opposition,timing\n";
    }
    while (std::getline(gaps,a)) {
        check(bool(std::getline(census,b)),"missing spatial row");
        std::replace(a.begin(),a.end(),',',' ');
        std::replace(b.begin(),b.end(),',',' ');
        std::istringstream gap(a), record(b);
        Clock opening, closing;
        int m,s;
        std::array<Clock,56> row{};
        check(bool(gap>>opening>>closing>>m>>s),"malformed gap");
        for (auto& field:row) check(bool(record>>field),"malformed spatial row");
        check(row[0]==opening && row[1]==Clock(m) && row[2]==Clock(s),"unmatched gap");
        const Clock cap=2*(m-s);
        if (m<=94 || (fill ? (row[4]<=cap || row[7]>cap) : row[7]<=cap)) continue;
        check(w.time<opening && opening<closing,"invalid clocks");
        w.runTo(opening);
        check(w.area==unsigned(m),"wrong opening area");
        std::vector<int> touched;
        std::vector<std::vector<Event>> lines(2*Walker::width);
        while (w.time<closing) {
            int c=w.cell, h=w.heading;
            w.step();
            int d=w.heading, code=4*((4+d-h)%4)+d;
            if (previous[c]<0) touched.push_back(c);
            if (previous[c]==code) {
                int x=c%Walker::width, y=c/Walker::width;
                check(((x+y)%2==0)==(d%2==1),"wrong departure axis");
                lines[d%2 ? x : Walker::width+y].push_back({(d%2 ? y:x)/2,d<2 ? 1:-1});
            }
            previous[c]=code;
        }
        check(int(touched.size())==s && w.area==unsigned(m) && !w.board[w.cell],"wrong gap");
        for (int c:touched) previous[c]=-1;
        if (fill) {
            centred15(opening,m,s,int(row[3]),lines);
            continue;
        }
        Total t;
        for (auto& line:lines) t.add(line);
        check(t.whole==int(row[3]) && t.best[1]==int(row[4]) && t.fixed==int(row[7]) &&
              t.centred==int(row[40]) && t.best[16]<=int(row[6]),"census disagreement");
        std::cout<<opening<<','<<m<<','<<2*(m-s)<<','<<t.whole<<','<<t.fixed<<','
                 <<t.centralOnly<<','<<t.centred;
        for (int i=1;i<=maxWidth;++i) std::cout<<','<<t.best[i];
        std::cout<<','<<t.opposed<<','<<t.timing<<'\n';
    }
    check(!std::getline(census,b),"extra spatial rows");
}
