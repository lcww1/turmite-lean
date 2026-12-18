// Independent audit of the tight prefix. Store a tape of signed pairs
// on each line. Whenever the line earns a unit of width, rerun its tape.
#include "alignment_walker.hpp"
#include <algorithm>
#include <iostream>
#include <fstream>
#include <vector>

struct Line {
    int sites=0,f=0,low=0,h=0;
    std::vector<int> tape;
    void apply(int value) {
        f+=value>0?1:-1;
        low=std::min(low,f);
        int b=sites/8;
        if(value==1) h=std::max({h,f-b,f-low-2*b});
    }
    void addSite() {
        if(++sites%8) return;
        f=low=h=0;
        for(int v:tape) apply(v);
    }
};
int main() {
    Walker w;
    w.runTo(9340743728ULL);
    check(w.area==1434965 && !w.board[w.cell],"opening");
    w.step();
    Clock a=w.time;
    unsigned laps=w.laps;
    constexpr int W=Walker::width,M=W/2;
    std::vector<Line> lines(2*W);
    std::vector<unsigned char> prev(W*W);
    std::cout<<"tick,laps,x,y,axis,index,sites,line_sites,delta,U,score,low,H\n";
    std::ofstream window("window.csv");
    window.exceptions(std::ios::badbit|std::ios::failbit);
    window<<"tick,x,y,d,axis,index,first,central,pending_out,step,b,score,low,H,if_plus,sites\n";
    int total=0,s=0;
    while(w.board[w.cell]) {
        int c=w.cell,x=w.x(),y=w.y(),odd=w.board[c]&1;
        w.step();
        int d=w.heading,k=d%2?c%W:W+c/W;
        Line& l=lines[k];
        int before=l.h;
        bool first=!prev[c];
        if(w.time-a>6088317 && w.time-a<=6088741) {
            int bearing=d%2?(x>0?1:3):(y>=0?0:2);
            bool ok=k!=W+M-1;
            bool pair=ok && odd && prev[c]==4+d;
            int step=pair?(d==bearing?1:-1):0;
            bool pending=ok && odd && prev[c]==4+bearing;
            int b=l.sites/8;
            int gain=std::max({l.h,l.f+1-b,l.f+1-l.low-2*b})-l.h;
            window<<w.time-a<<','<<x<<','<<y<<','<<d<<','<<(k>=W)<<','<<k%W-M<<','<<first
                  <<','<<(std::abs(x)+std::abs(y+1)+1<512)<<','<<pending<<','<<step
                  <<','<<b<<','<<l.f<<','<<l.low<<','<<l.h<<','<<gain<<','<<s<<'\n';
        }
        if(first) {++s;l.addSite();}
        if(odd && prev[c]==4+d && k!=W+M-1) {
            bool out=(d<2)==(d%2?x>0:y>=0);
            int value=out?(std::abs(x)+std::abs(y+1)+1<512?1:2):-1;
            l.tape.push_back(value);
            l.apply(value);
        }
        prev[c]=odd?1:4+d;
        total+=l.h-before;
        if(l.h!=before || (first && s>=253100))
            std::cout<<w.time-a<<','<<w.laps-laps<<','<<x<<','<<y<<','<<(k>=W)<<','<<k%W-M
                     <<','<<s<<','<<l.sites<<','<<l.h-before<<','<<total<<','<<l.f<<','<<l.low
                     <<','<<l.h<<'\n';
    }
    window.close();
    check(w.time==9346843321ULL && s==257670 && total==2752,"closing");
    check(bool(std::cout.flush()),"table");
}
