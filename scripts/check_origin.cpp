// Recover alignment from directions, check reversal within every complete
// lap and recompute the strict split from lists of time-stamped events.
#include "alignment_walker.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <string>
#include <utility>

struct Score {
    int z=0,lo=0,hi=0;
    void add(int d) { z+=d; lo=std::min(lo,z); hi=std::max(hi,z); }
    int width() const { return hi-lo; }
};
using Tape=std::vector<unsigned char>;
using Hits=std::vector<std::pair<int,int>>;
using Lines=std::map<std::pair<bool,int>,std::map<int,Hits>>;
struct Site { int turn=-1,out=-1; };

int cost(const Hits& hits) {
    Score s;
    for(auto e:hits) s.add(e.second);
    return s.width();
}

// Backwards recurrence. Intervals are priced by merging sorted events,
// independently of the forward window updates in origin_geometry.cpp.
int optimum(const std::map<int,Hits>& slots,int limit) {
    if(slots.empty()) return 0;
    int low=slots.begin()->first, n=slots.rbegin()->first-low+1;
    std::vector<int> price(n+1);
    for(int i=n-1;i>=0;--i) {
        Hits current;
        for(int j=i;j<std::min(n,i+limit);++j) {
            auto it=slots.find(low+j);
            if(it!=slots.end()) {
                const auto& add=it->second;
                Hits sorted;
                sorted.reserve(current.size()+add.size());
                std::merge(current.begin(),current.end(),add.begin(),add.end(),std::back_inserter(sorted));
                current.swap(sorted);
            }
            int candidate=cost(current)+price[j+1];
            if(j==i || candidate<price[i]) price[i]=candidate;
        }
    }
    return price[0];
}

void split(const Lines& lines,int r,int limit) {
    int total=0,axis=0,outer=0;
    for(const auto& [line,entries]:lines) {
        auto [row,k]=line;
        Hits core;
        std::map<int,Hits> before,after;
        for(auto& [slot,hits]:entries) {
            // slot here is the physical coordinate along the line.
            int x=row ? slot:k, y=row ? k:slot;
            if(std::abs(x)<=r && std::abs(2*y+1)<=2*r+1)
                core.insert(core.end(),hits.begin(),hits.end());
            else {
                bool meets=row ? std::abs(2*k+1)<=2*r+1 : std::abs(k)<=r;
                auto& side=meets && slot<0 ? before:after;
                side[(slot+Walker::half)/2]=hits;
            }
        }
        std::sort(core.begin(),core.end());
        int c=cost(core);
        total+=c;
        if(row && k==-1) axis=c;
        outer+=optimum(before,limit)+optimum(after,limit);
    }
    std::cout<<','<<total<<','<<axis<<','<<outer;
}

void verify(const Tape& tape,Clock a,int x,int y,int h) {
    constexpr int H=Walker::half,W=Walker::width;
    std::vector<int> index(W*W,-1);
    std::vector<Site> seen;
    std::map<int,Score> upper;
    Lines lines;
    Score axis;
    int first=-1,returns=0,south=0,p=0,q=0,largest=0,full=0;
    for(int t=0;t<int(tape.size());++t) {
        int d=tape[t], turn=(4+d-h)%4;
        check(std::abs(x)<H && std::abs(y)<H && d<4 && (turn==1 || turn==3),"bad step");
        if(y==0 && x && x%2==0) check(h==2,"wrong upper input");
        if(y==-1 && x==0 && d==2) ++south;
        int& i=index[(y+H)*W+x+H];
        if(i<0) { i=int(seen.size()); seen.emplace_back(); }
        Site& site=seen[i];
        if(site.turn==turn && site.out==d) {
            int sign=d<2 ? 1:-1;
            bool row=d%2==0;
            if(y==-1 && row) {
                check((x==0)==(d==0),"wrong return-row sign");
                p+=sign==1;
                q+=sign==-1;
                axis.add(sign);
            }
            if(y==0 && x && !row) {
                upper[x].add(sign);
                largest=std::max(largest,upper[x].width());
            }
            lines[{row,row ? y:x}][row ? x:y].emplace_back(t,sign);
        }
        site={turn,d};
        x+=(d==1)-(d==3);
        y+=(d==0)-(d==2);
        h=d;
        if(!x && !y && h==0) {
            ++returns;
            if(first>=0) {
                ++full;
                for(int j=first;j<=t;++j) {
                    int incoming=j==first ? 0:tape[j-1];
                    check(tape[t-(j-first)]==(4-incoming)%4,"mirror step failed");
                }
            }
            first=t+1;
        }
    }
    check(largest<=1 && 2*p+south<=returns+1,"mirror or gate bound failed");
    std::cout<<a<<','<<seen.size()<<','<<returns<<','<<full<<','<<south<<','<<p<<','<<q
             <<','<<axis.lo<<','<<axis.hi<<','<<largest;
    split(lines,24,14);
    split(lines,64,9);
    std::cout<<'\n';
}

int main(int argc,char** argv) {
    check(argc==2,"check-origin TAPE_DIRECTORY");
    std::cout<<"opening,sites,returns,internal_laps,gate_south,north_pairs,south_pairs,axis_lo,axis_hi,"
               "max_upper,core24,axis24,outside14,core64,axis64,outside9\n";
    std::filesystem::path dir(argv[1]);
    std::ifstream windows(dir/"windows.txt");
    check(bool(windows),"no manifest");
    Clock key,a,b;
    int area,x,y,h;
    while(windows>>key>>a>>b>>area>>x>>y>>h) {
        std::ifstream input(dir/(std::to_string(key)+".bin"),std::ios::binary);
        Tape tape(std::istreambuf_iterator<char>(input),{});
        check(tape.size()==b-a,"wrong length");
        verify(tape,a,x,y,h);
    }
    check(windows.eof(),"invalid manifest");
    // This additional critical gap is outside the four archived tapes.
    // Generate only its headings from the common blank walker.
    Walker w;
    constexpr Clock start=1192190972,end=1198764745;
    w.runTo(start);
    x=w.x(); y=w.y(); h=w.heading;
    Tape tape;
    while(w.time<end) { w.step(); tape.push_back(w.heading); }
    verify(tape,start,x,y,h);
}
