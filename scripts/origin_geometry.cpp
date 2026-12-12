// Cross-check the physical return edge and test a strict split about its
// midpoint. Do not allow a group to straddle the boundary of the core.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

struct Span {
    int value=0, lo=0, hi=0;
    void add(int sign) {
        value+=sign;
        lo=std::min(value,lo);
        hi=std::max(value,hi);
    }
    int cost() const { return hi-lo; }
};

struct Completion { int slot, sign; };
using Line=std::vector<Completion>;
constexpr int limit=14;
constexpr std::array radii{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,24,
                           26,28,30,32,36,40,48,56,64,80,96,128,160,192,256};
using Costs=std::array<int,limit+1>;
struct Region {
    int centre=0, axis=0;
    Costs outside{};
};

struct Audit {
    std::array<Region,radii.size()> result{};
    Costs unsplit{};
    int raw=0;

    // Compute interval costs once, then reuse both prefix and suffix
    // optima for every choice of the central rectangle.
    void add(int key,const Line& events) {
        const bool row=key>=Walker::width;
        const int fixed=key%Walker::width-Walker::half;
        const int parity=(key%2)^int(row);
        int low=Walker::width,high=0;
        Span whole;
        for (auto e:events) {
            whole.add(e.sign);
            low=std::min(low,e.slot);
            high=std::max(high,e.slot+1);
        }
        raw+=whole.cost();
        int n=high-low;
        std::vector<std::array<Span,limit+1>> windows(n+1);
        for (auto e:events) {
            int u=e.slot-low;
            for(int j=u+1;j<=std::min(n,u+limit);++j)
                for(int w=j-u;w<=std::min(j,limit);++w)
                    windows[j][w].add(e.sign);
        }
        std::vector<Costs> left(n+1),right(n+1);
        for(int cap=1;cap<=limit;++cap) {
            for(int j=1;j<=n;++j) {
                int best=left[j-1][cap]+windows[j][1].cost();
                for(int w=2;w<=std::min(j,cap);++w)
                    best=std::min(best,left[j-w][cap]+windows[j][w].cost());
                left[j][cap]=best;
            }
            for(int j=n-1;j>=0;--j) {
                int best=right[j+1][cap]+windows[j+1][1].cost();
                for(int w=2;w<=std::min(n-j,cap);++w)
                    best=std::min(best,right[j+w][cap]+windows[j+w][w].cost());
                right[j][cap]=best;
            }
            check(left[n][cap]==right[0][cap] && whole.cost()<=left[n][cap],
                  "prefix/suffix disagreement");
            unsplit[cap]+=left[n][cap];
        }
        for(size_t i=0;i<radii.size();++i) {
            auto& a=result[i];
            int r=radii[i];
            // Core: -r <= x <= r, -r-1 <= y <= r. Along-coordinate
            // of slot j is 2*(low+j) - half + parity.
            int first=0,after=0;
            if(fixed>=-r-int(row) && fixed<=r) {
                const int base=Walker::half-parity;
                first=std::clamp((base-r-int(!row)+1)/2-low,0,n);
                after=std::clamp((base+r)/2+1-low,0,n);
            }
            Span inside;
            if(first<after)
                for(auto e:events)
                    if(first<=e.slot-low && e.slot-low<after) inside.add(e.sign);
            a.centre+=inside.cost();
            if(row && fixed==-1) a.axis+=inside.cost();
            for(int w=1;w<=limit;++w) {
                int exterior=left[first][w]+right[after][w];
                check(whole.cost()<=exterior+inside.cost(),"split below line");
                a.outside[w]+=exterior;
            }
        }
    }
};

int main(int argc,char** argv) {
    check(argc==4,"origin-geometry MEASURED_CSV SPATIAL_CSV CORE_OUTPUT");
    std::ifstream gaps(argv[1]), spatial(argv[2]);
    std::ofstream cores(argv[3]);
    std::string a,b;
    check(cores && std::getline(gaps,a) && std::getline(spatial,b),"missing file");
    std::cout<<"opening,area,sites,returns,gate_south,north_pairs,south_pairs,axis_lo,axis_hi,C\n";
    cores<<"opening,area,sites,radius,core,core_axis";
    for(int w=1;w<=limit;++w) cores<<",outside_"<<w;
    cores<<'\n';
    Walker w;
    std::vector<unsigned char> state(w.width*w.width);
    std::vector<Line> lines(2*w.width);
    while(std::getline(gaps,a)) {
        check(bool(std::getline(spatial,b)),"missing spatial row");
        std::replace(a.begin(),a.end(),',',' ');
        std::replace(b.begin(),b.end(),',',' ');
        std::istringstream gap(a),record(b);
        Clock start,stop;
        int m,s;
        std::array<Clock,56> row{};
        check(bool(gap>>start>>stop>>m>>s),"malformed gap");
        for(auto& x:row) check(bool(record>>x),"malformed spatial row");
        check(row[0]==start && row[1]==Clock(m) && row[2]==Clock(s),"mismatched row");
        bool optimise=m>94 && row[4]>Clock(2*(m-s));
        check(w.time<start && start<stop,"clocks");
        w.runTo(start-1);
        check(!w.board[w.cell],"opening discovery");
        w.step();
        check(w.area==unsigned(m),"opening area");
        int returns=0, gateSouth=0, plus=0, minus=0, pairs=0;
        bool lastSouth=false;
        unsigned laps=w.laps;
        Span axis;
        std::vector<int> touched,active;
        while(w.time<stop) {
            int cell=w.cell,x=w.x(),y=w.y();
            bool even=!(w.board[cell]&1);
            w.step();
            int d=w.heading;
            auto& z=state[cell];
            if(!z) touched.push_back(cell);
            if(y==-1 && d%2==0) {
                check(d!=0 || x==0,"off-axis north");
                if(x==0) {
                    check(!lastSouth || d==0,"successive south at gate");
                    lastSouth=d==2;
                    returns+=d==0;
                    gateSouth+=d==2;
                }
            }
            if(even) {z=4+d;continue;}
            if(z==4+d) {
                ++pairs;
                int sign=d<2 ? 1:-1;
                if(y==-1 && d%2==0) {
                    check((x==0)==(d==0),"wrong sign on return row");
                    plus+=d==0;
                    minus+=d==2;
                    axis.add(sign);
                }
                if(optimise) {
                    int k=d%2 ? w.half+x : w.width+w.half+y;
                    if(lines[k].empty()) active.push_back(k);
                    lines[k].push_back({(w.half+(d%2 ? y:x))/2,sign});
                }
            }
            z=1;
        }
        check(int(touched.size())==s && w.area==unsigned(m) && !w.board[w.cell],"gap mismatch");
        check(w.laps-laps==unsigned(returns) && 2*plus<=returns &&
              std::abs(returns-gateSouth-2*plus)<=2 && axis.cost()<=std::max(plus,minus) &&
              int(row[3])>=axis.cost() && pairs>=plus+minus,"return balance");
        std::cout<<start<<','<<m<<','<<s<<','<<returns<<','<<gateSouth<<','<<plus<<','
                 <<minus<<','<<axis.lo<<','<<axis.hi<<','<<row[3]<<'\n';
        if(optimise) {
            Audit audit;
            for(int k:active) {
                audit.add(k,lines[k]);
                lines[k].clear();
            }
            check(audit.raw==int(row[3]) && audit.unsplit[1]==int(row[4]),"wrong range");
            auto emit=[&](int r,int centre,int coreAxis,const Costs& outside) {
                cores<<start<<','<<m<<','<<s<<','<<r<<','<<centre<<','<<coreAxis;
                for(int j=1;j<=limit;++j) cores<<','<<outside[j];
                cores<<'\n';
            };
            emit(-1,0,0,audit.unsplit);
            for(size_t i=0;i<radii.size();++i) {
                const auto& c=audit.result[i];
                emit(radii[i],c.centre,c.axis,c.outside);
            }
            cores.flush();
        }
        for(int c:touched) state[c]=0;
    }
    check(!std::getline(spatial,b) && cores && std::cout,"bad table length or write failure");
}
