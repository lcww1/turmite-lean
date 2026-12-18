// Revisit selected gaps without storing a tape. Snapshot each line's
// adjoining forward cuts at the first clock attaining its final height.
#include "alignment_walker.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int W=Walker::width,M=W/2;
int sign(int k) { return (k<W?k>M:k>=W+M)?1:-1; }
struct Peak {
    Clock tick=0;
    int f=0,toll=0,left=0,right=0,raw=0,seen=0,laps=0;
};
struct Line {
    int sites=0,used=0,f=0,lo=0,physical=0,h=0,visits=0;
    Peak peak;
};
void inspect(Walker& w,unsigned m,std::vector<Line>& lines) {
    std::vector<int> cuts(2*W);
    std::vector<unsigned char> prev(W*W);
    int size=0;
    while(w.area<m) w.step();
    Clock a=w.time;
    while(w.board[w.cell]) {
        int c=w.cell,x=w.x(),y=w.y(),r=w.board[c]&2;
        w.step();
        int d=w.heading,k=d%2?c%W:W+c/W,tag=1+2*r+d;
        if(!prev[c]) {
            ++size;++lines[k].used;
            ++lines[c%W].visits;++lines[W+c/W].visits;
        }
        bool complete=prev[c]==tag;
        prev[c]=tag;
        if(d<2) ++cuts[k];
        auto& l=lines[k];
        int b=l.sites/8,step=(d<2?1:-1)*sign(k);
        l.physical+=step;
        if(!complete || !l.sites) continue;
        l.f+=step;l.lo=std::min(l.lo,l.f);
        int toll=std::min(b,l.lo+2*b);
        if(step>0 && std::abs(x)+std::abs(y+1)+1<512 && l.f-toll>l.h) {
            l.h=l.f-toll;
            l.peak={w.time-a,l.f,toll,cuts[k-1],cuts[k],l.physical,size,int(w.laps)};
        }
    }
    for(int k=1;k<2*W-1;++k) if(lines[k].sites) {
        auto& l=lines[k];auto& r=lines[k+1];
        check(l.used==l.sites && l.h>0,"site count");
        if(!r.sites || sign(k)!=sign(k+1)) continue;
        auto p=l.peak,q=r.peak;
        int s=sign(k);
        int edge=s*(p.right-q.left),outer=s*(q.right-p.left);
        int ends=p.raw-s*(p.right-p.left)+q.raw-s*(q.right-q.left);
        int tail=2*(p.f+q.f)-p.raw-q.raw,toll=p.toll+q.toll;
        int pieces=std::abs(q.laps-p.laps)+1,strip=l.visits+r.visits;
        check(2*(l.h+r.h)==edge+outer+ends+tail-2*toll,"clock identity");
        check(std::abs(ends)<=2 && 4LL*std::abs(edge)<=1LL*pieces*(strip+3),"strip");
        std::cout<<m<<','<<(k>=W)<<','<<k%W-M<<','<<l.h<<','<<r.h<<','<<p.tick<<','<<q.tick
                 <<','<<p.seen<<','<<q.seen<<','<<pieces<<','<<strip<<','<<s<<','<<p.right
                 <<','<<q.left<<','<<edge<<','<<outer<<','<<ends<<','<<tail<<','<<toll<<'\n';
    }
}
}

int main(int argc,char** argv) {
    check(argc==2,"height_pairs blank|anchor < targets.txt");
    Walker w;
    std::string anchor=argv[1];
    if(anchor!="blank") {
        int x,y,width;
        std::string word;
        std::ifstream in(anchor,std::ios::binary);
        check(bool(in>>word>>w.time>>w.area>>x>>y>>w.heading>>w.laps>>width),"anchor");
        check(width==W && word=="LLRR" && in.get()=='\n',"header");
        w.cell=w.origin+x+y*W;
        in.read(reinterpret_cast<char*>(w.board.data()),W*W);
        check(in.gcount()==W*W && in.get()==-1 && !w.board[w.cell],"board");
    }
    unsigned m,n;
    std::cout<<"area,axis,index,H_left,H_right,t_left,t_right,seen_left,seen_right,pieces,"
               "strip,sign,C_left,C_right,switch,outer,ends,tail,price\n";
    while(std::cin>>m>>n) {
        std::vector<Line> lines(2*W);
        for(unsigned j=0;j<n;++j) {
            int axis,i,s;
            check(bool(std::cin>>axis>>i>>s),"target");
            lines.at(axis*W+M+i).sites=s;
        }
        check(w.area<m,"target order");
        inspect(w,m,lines);
    }
    check(bool(std::cout.flush()) && std::cin.eof(),"table");
}
