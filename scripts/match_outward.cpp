// Separate blank implementation. Reconstruct aligned completions from turns,
// then match demand to the most distant available low-use sites first.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N=8192,M=N/2;
using Clock=std::uint64_t;
void require(bool p,const char* reason) { if(!p) throw std::runtime_error(reason); }

struct Line { int s=0,f=0,east=0,west=0; };
struct Match {
    int capacity=0;
    int retreat=0;
    int halvings=0;
    void run(const std::vector<int>& supply,const std::vector<int>& need) {
        int available=0,asked=0,at=int(supply.size()),left=0;
        capacity=std::numeric_limits<int>::max();
        for(int j=int(need.size())-1;j>=0;--j) {
            available+=supply[j];
            asked+=need[j];
            if(asked) capacity=std::min(capacity,available/asked);
            if(need[j]) {
                int target=64*need[j];
                while(left<target && at>0) left+=supply[--at];
                if(left<target) { retreat=-1; halvings=-1; }
                else if(retreat>=0) {
                    retreat=std::max(retreat,j-at);
                    halvings=std::max(halvings,j-2*at);
                }
                left-=target;
            }
        }
        if(!asked) capacity=0;
    }
};
struct Scan {
    std::vector<unsigned> local=std::vector<unsigned>(N*N);
    std::vector<unsigned char> grid=std::vector<unsigned char>(N*N);
    std::vector<int> touched,pairs,active;
    std::vector<Line> lines=std::vector<Line>(2*N);
    Clock start=0;
    int origin=N*M+M,cell=origin,h=0,area=0,r=0,skipped=0,measured=0;
    Scan() {
        for(int i=0;i<N;++i) grid[i]=grid[(N-1)*N+i]=grid[i*N]=grid[i*N+N-1]=5;
    }
    static int radius(int c) {
        return std::abs(c%N-M)+std::abs(c/N-(M+1));
    }
    void close(Clock end) {
        if(r) {
            ++measured;
            measure(end);
        } else {
            require(pairs.empty(),"unmatched return clock");
            ++skipped;
        }
        for(int c:touched) local[c]=0;
        for(int k:active) lines[k]={};
        touched.clear(); pairs.clear(); active.clear(); r=0;
    }
    void measure(Clock end) {
        int maxDist=0;
        for(int c:touched) maxDist=std::max(maxDist,radius(c));
        std::vector<int> need(maxDist+1),all(maxDist+1),few(maxDist+1),light(maxDist+1);
        int charged=0;
        for(int code:pairs) {
            int d=code%4,c=code/4,x=c%N-M,y=M-c/N;
            auto& l=lines[d%2?M+x:N+M+y];
            l.f+=d<2?1:-1;
            int b=l.s/8,up=std::max(l.east,l.f+l.west-b),down=std::max(l.west,l.east-l.f-b);
            bool positive=d%2?x>0:y>=0;
            if(positive ? up>l.east : down>l.west) {
                int target=radius(c)+1;
                require(target<=maxDist,"unvisited shell");
                ++need[target]; ++charged;
            }
            l.east=up; l.west=down;
        }
        for(int c:touched) {
            int j=radius(c);
            ++all[j];
            few[j]+=(local[c]>>4)<=16;
            light[j]+=(local[c]>>4)<=32;
        }
        Match a,b,c;
        a.run(all,need); b.run(few,need); c.run(light,need);
        int total=0,rare=0;
        for(int j=0;j<=maxDist;j++) {total+=light[j]; rare+=few[j];}
        std::cout<<start<<','<<end<<','<<area<<','<<touched.size()<<','<<r<<','<<charged
                 <<','<<maxDist<<','<<rare<<','<<total<<','<<b.capacity<<','<<c.capacity<<','<<a.capacity
                 <<','<<b.retreat<<','<<c.retreat<<','<<a.retreat<<','<<c.halvings<<'\n';
    }
    void run(Clock steps) {
        const int off[4]={-N,1,N,-1},turn[5]={0,3,3,1,1};
        for(Clock j=0;j<steps;++j) {
            int s=grid[cell];
            if(!s) {
                if(start) close(j);
                ++area;
                start=j+1; s=1;
            }
            require(s!=5,"walk outside guard");
            int d=(h+turn[s])%4;
            if(j>=start) {
                auto& prev=local[cell];
                int k=d%2 ? cell%N : N+N-cell/N;
                if(!prev) {
                    touched.push_back(cell);
                    if(!lines[k].s++) active.push_back(k);
                }
                unsigned code=4*turn[s]+d;
                if((prev&15)==code && k!=N+M-1) pairs.push_back(4*cell+d);
                prev=(prev&~15u)+16+code;
            }
            grid[cell]=s%4+1;
            cell+=off[d];
            h=d;
            r+=j>=start && cell==origin && h==0;
            if(j+1==steps || j+1==60000000000ULL)
                std::cerr<<"steps="<<j+1<<" area="<<area<<" no_return="<<skipped
                         <<" measured="<<measured<<" unfinished="<<j+1-start<<'\n';
        }
    }
};
}
int main(int argc,char**argv) {
    require(argc==2,"match-outward STEPS");
    std::cout<<"opening,closing,area,sites,returns,O,outermost,sites16,sites32,q16,q32,qall,"
                "retreat16,retreat32,retreat_all,half_deficit32\n";
    Scan walker;
    walker.run(std::stoull(argv[1]));
    require(bool(std::cout.flush()),"write failure");
}
