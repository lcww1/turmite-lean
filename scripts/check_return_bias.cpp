// Match each positive lap unit to the most recent unused inward
// unit. Measure how many such matches span each return. The source
// tapes and stress replay are the same inputs as check_peak_words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int H=4096,W=H*2;
using Clock=std::uint64_t;
void require(bool ok) { if(!ok) throw std::runtime_error("return match mismatch"); }
struct Change { int lap,delta; };
struct Summary {
    int gains=0,matched=0,one=0,longGap=0,span=0,live=0;
    int peak=0,boundary=0;
};
struct Line {
    int sites=0;
    std::vector<Change> events;
    void push(int lap,int sign) {
        if(events.empty() || events.back().lap!=lap) events.push_back({lap,0});
        events.back().delta+=sign;
    }
    Summary count() const {
        Summary z;
        std::vector<int> stock;
        std::vector<int> live(events.size()+1);
        int f=0;
        for(int i=0;i<int(events.size());++i) {
            auto [lap,d]=events[i];
            f+=d;
            z.peak=std::max(z.peak,f);
            if(d<0) stock.insert(stock.end(),-d,i);
            else {
                z.gains+=d;
                int use=std::min(d,int(stock.size()));
                z.matched+=use;
                for(int n=0;n<use;++n) {
                    int j=stock.back(); stock.pop_back();
                    int span=lap-events[j].lap;
                    require(span>=1);
                    z.one+=span==1;
                    z.longGap+=span>=100;
                    z.span=std::max(z.span,span);
                    ++live[j]; --live[i];
                }
            }
        }
        int open=0;
        for(int d:live) {
            open+=d;
            z.live=std::max(z.live,open);
        }
        require(open==0 && z.gains==z.peak+z.matched);
        z.boundary=std::max(0,z.peak-sites/8);
        return z;
    }
};
struct Audit {
    std::vector<unsigned char> last=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    int x,y,h,r=0,sites=0;
    Audit(int x0,int y0,int h0):x(x0),y(y0),h(h0) {}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H && std::abs(y)<H);
        int turn=(d-h+4)%4,cell=(H+y)*W+H+x;
        require(turn%2==1);
        int k=d%2?H+x:W+H+y;
        auto& l=lines[k];
        if(!last[cell]) {++sites; ++l.sites;}
        bool inward=d%2 ? (d==1?x<=0:x>0) : (d==0?y< -1:y>=0);
        int sign=inward?-1:1;
        if(last[cell]==turn*4+d && k!=W+H-1) {
            l.push(r,sign);
        }
        last[cell]=turn*4+d;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        r+=(x==0 && y==0 && h==0);
    }
    void report(int area) const {
        int gains=0,matched=0,one=0,longGap=0,span=0,need=0,peak=0,boundary=0;
        int zero=0,largest=0,where=H;
        for(int k=0;k<2*W;++k) {
            if(lines[k].events.empty()) continue;
            auto z=lines[k].count();
            gains+=z.gains; matched+=z.matched; one+=z.one; longGap+=z.longGap;
            span=std::max(span,z.span);
            need+=z.live; peak+=z.peak; boundary+=z.boundary;
            if(k==H) zero=z.live;
            if(z.live>largest) {largest=z.live; where=k;}
        }
        std::cout<<area<<','<<sites<<','<<r<<','<<gains<<','<<matched<<','<<one<<','<<longGap<<','
                 <<span<<','<<peak<<','<<boundary<<','<<need<<','<<zero<<','<<largest<<','
                 <<lines[where].sites<<'\n';
    }
};
// A fifth case outside the archived tapes. Find it by area alone on
// an independently initialized board, using the positive-y-down layout.
void stress() {
    constexpr int target=1434966;
    std::vector<unsigned char> board(W*W);
    constexpr int jump[4]={-W,1,W,-1};
    int c=W*H+H,h=0,m=0;
    for(Clock j=0;;++j) {
        require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
        auto& s=board[c];
        if(!s) {++m; s=1;}
        h=(h+(s<3?3:1))%4;
        s=s%4+1;
        c+=jump[h];
        if(m!=target) continue;
        require(j+1==9340743729ULL);
        Audit a(c%W-H,H-c/W,h);
        while(board[c]) {
            require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
            auto& v=board[c];
            h=(h+(v<3?3:1))%4;
            a.read(h);
            v=v%4+1;
            c+=jump[h];
            ++j;
        }
        require(j+1==9346843321ULL);
        a.report(m);
        return;
    }
}
}
int main(int argc,char** argv) {
    require(argc==2);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,sites,returns,gains,matched,next,at_least_100,max_span,records,L,need,"
                "need_zero,max_need,sites_max\n";
    while(file>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir+"/"+std::to_string(key)+".bin",std::ios::binary);
        Audit check(x,y,h);
        for(Clock j=a;j<b;j++) check.read(tape.get());
        require(tape.get()==-1);
        check.report(m);
        ++n;
    }
    require(n==4);
    std::cout.flush();
    stress();
    require(bool(std::cout.flush()));
}
