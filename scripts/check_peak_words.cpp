// Independent audit. Infer an aligned reinforcing pair from two
// consecutive equal turns and exits at a cell. Materialize each line's
// sign word and delete adjacent -+ pairs simultaneously in each round.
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
void require(bool ok) { if(!ok) throw std::runtime_error("peak word mismatch"); }
constexpr std::array depths{0,1,2,4,8,16};

struct Line {
    std::vector<int> word;
    std::array<int,depths.size()> top{};
    int sites=0,lap=-1,base=0,lead=0,at=0,high=0,start=0,end=0;
    int forward=0,backward=0,adjusted=0,passes=0;
    void close() {
        int round=0;
        for(;;) {
            int positive=std::count(word.begin(),word.end(),1);
            int candidate=base+positive;
            for(size_t i=0;i<depths.size();++i)
                if(round==depths[i]) top[i]=std::max(top[i],candidate);
            // A level contributes once, at its own depth. When stable
            // all deeper levels receive the same candidate.
            size_t write=0;
            for(size_t i=0;i<word.size();++i) {
                if(i+1<word.size() && word[i]==-1 && word[i+1]==1) ++i;
                else word[write++]=word[i];
            }
            if(write==word.size()) {
                require(candidate==end);
                for(size_t i=0;i<depths.size();++i)
                    if(round<=depths[i]) top[i]=std::max(top[i],candidate);
                break;
            }
            word.resize(write);
            ++round;
        }
        passes=std::max(passes,round);
        word.clear();
    }
    void push(int r,int sign) {
        if(lap!=r) {
            if(lap!=-1) close();
            base=start; end=base; lap=r;
        }
        word.push_back(sign);
        start+=sign;
        end=std::max(end,start);
        if(start>high) { high=start; at=lead; }
    }
    void charge(int sign) {
        int b=sites/8;
        int before=forward;
        start+=sign;
        forward=std::max(forward,start+backward-b);
        backward=std::max(backward,before-start-b);
        adjusted=std::max(adjusted,start+backward-std::max(b,high));
    }
};

struct Audit {
    std::vector<unsigned char> last=std::vector<unsigned char>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    std::vector<int> events;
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
        l.lead+=sign;
        if(last[cell]==turn*4+d && k!=W+H-1) {
            l.push(r,sign);
            events.push_back(sign*(k+1));
        }
        last[cell]=turn*4+d;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        r+=(x==0 && y==0 && h==0);
    }
    void report(int area) {
        for(auto& l:lines) {
            if(l.lap!=-1) l.close();
            l.start=0;
        }
        for(int e:events) lines[std::abs(e)-1].charge(e>0?1:-1);
        std::array<int,depths.size()> sums{};
        int o=0,peak=0,extra=0,maxPasses=0,largest=0,best=H;
        for(int k=0;k<2*W;++k) {
            const auto& l=lines[k];
            int p=std::max(0,l.high-l.sites/8);
            require(l.forward==l.adjusted+p);
            o+=l.forward; peak+=p; extra+=l.adjusted;
            if(p>largest) { largest=p; best=k; }
            maxPasses=std::max(maxPasses,l.passes);
            for(size_t i=0;i<sums.size();++i) {
                require(l.high<=l.top[i]);
                sums[i]+=std::max(0,l.top[i]-l.sites/8);
            }
        }
        std::cout<<area<<','<<sites<<','<<r<<','<<o<<','<<peak<<','<<extra;
        for(auto v:sums) std::cout<<','<<v;
        std::cout<<','<<maxPasses<<','<<(best<W?'x':'y')<<','<<best%W-H<<','<<largest;
        for(int k:{best,H}) {
            const auto& l=lines[k];
            std::cout<<','<<l.sites<<','<<l.high<<','<<l.at<<','<<2*l.high-l.at
                     <<','<<l.start<<','<<l.forward;
        }
        std::cout<<'\n';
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
    std::cout<<"area,sites,returns,O,peak,rebound,lap_bound,adjacent,round2,round4,round8,round16,"
                "passes,axis,line,largest,sites_best,high_best,raw_best,tail_best,final_best,O_best,"
                "sites_zero,high_zero,raw_zero,tail_zero,final_zero,O_zero\n";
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
