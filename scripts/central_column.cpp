// Inspect one column of one gap. Run every fixed tolerance from zero
// to the final width in parallel, then check heights backwards directly.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

struct Point { Clock time; unsigned laps; int y,sites,step; };

int main(int argc,char** argv) {
    check(argc==3,"central_column blank|anchor opening_area");
    Walker w;
    std::string anchor=argv[1];
    if(anchor!="blank") {
        int x,y,width;
        std::string word;
        std::ifstream in(anchor,std::ios::binary);
        check(bool(in>>word>>w.time>>w.area>>x>>y>>w.heading>>w.laps>>width),"anchor");
        check(width==w.width && word=="LLRR" && in.get()=='\n',"header");
        w.cell=w.origin+x+y*w.width;
        in.read(reinterpret_cast<char*>(w.board.data()),w.board.size());
        check(in.gcount()==w.width*w.width && in.get()==-1,"board");
    }
    unsigned m=std::stoul(argv[2]);
    check(w.area<m,"late anchor");
    while(w.area<m) w.step();
    unsigned start=w.laps;
    std::vector<int> last(w.width),times(w.width);
    int sites=0;
    std::vector<Point> path;
    while(w.board[w.cell]) {
        if(w.x()!=0 || w.y()%2!=0) {w.step();continue;}
        int y=w.y(),turn=(w.board[w.cell]&2);
        unsigned lap=w.laps-start;
        w.step();
        check(w.heading%2==1,"horizontal");
        int tag=1+turn*2+w.heading;
        int& prev=last[y+w.half];
        if(!prev) ++sites;
        if(prev==tag) path.push_back({w.time-1,lap,y,sites,w.heading==3?1:-1});
        prev=tag;
    }
    int b=sites/8,h=0,peak=0,lo=0,prev=0,n=0,erased=0,wide=0;
    std::vector<int> scores{0},held(b+1);
    Clock bottom=0;
    std::cout<<"area,time,lap,y,seen,b,score,record,reuse,critical,previous,low,bottom_time\n";
    for(auto p:path) {
        h+=p.step;
        if(h<lo) {lo=h;bottom=p.time;}
        bool central=std::abs(p.y+1)+1<512;
        bool clip=held[b]+p.step>b;
        int j=p.sites/8;
        if(central && !clip && held[j]+p.step>j) ++erased;
        for(int i=0;i<=b;++i) {
            int v=held[i]+p.step;
            if(i<b && held[i+1]+p.step>i+1) check(v>i,"nesting");
            held[i]=std::clamp(v,-i,i);
        }
        if(clip && central) {
            int low=h;
            bool reached=false;
            for(auto it=scores.rbegin();it!=scores.rend();++it) {
                if(*it>=h) {reached=true;break;}
                low=std::min(low,*it);
            }
            int critical=std::max(reached?0:h,(h-low+1)/2);
            check(critical>b && reached==(h<=peak),"backward scan");
            wide=std::max(wide,critical-b);
            int count=times[p.y+w.half]++;
            std::cout<<m<<','<<p.time<<','<<p.laps<<','<<p.y<<','<<p.sites<<','<<b<<','<<h
                     <<','<<(h>peak && h>b)<<','<<count<<','<<critical<<','<<prev<<','<<lo
                     <<','<<bottom<<'\n';
            ++n;prev=h;lo=h;bottom=p.time;
        }
        peak=std::max(peak,h);
        scores.push_back(h);
    }
    std::cerr<<m<<" sites "<<sites<<" clips "<<n<<" erased "<<erased<<" extra "<<wide<<'\n';
    check(bool(std::cout.flush()),"table");
}
