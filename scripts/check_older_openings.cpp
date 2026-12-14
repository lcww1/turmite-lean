// Independent tape audit. Infer openings from turns and predict the
// sign at the next visit from lap parity. Record each contact on each line.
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
void require(bool ok) { if(!ok) throw std::runtime_error("record mismatch"); }

struct Match { int lap,cell,opened,contact,seen; Clock tick; };
struct Line { int sites=0,recent=-1,prior=-1; std::vector<Match> hits; };
struct Site { int lap=-1,reads=0,returns=0; unsigned char code=0; };
struct Audit {
    std::vector<Site> last=std::vector<Site>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    Clock time;
    int x,y,h,r=0,sites=0;
    Audit(int x0,int y0,int h0,Clock a):time(a),x(x0),y(y0),h(h0) {}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H && std::abs(y)<H);
        int turn=(d-h+4)%4,cell=(H+y)*W+H+x;
        require(turn%2==1);
        int k=d%2?H+x:W+H+y;
        auto& l=lines[k];
        auto& prev=last[cell];
        if(!prev.code) {++l.sites; ++sites;}
        ++prev.reads;
        if(l.recent!=r) {l.prior=l.recent; l.recent=r;}
        if(prev.lap!=r && prev.lap>=0 && prev.lap<l.prior) ++prev.returns;
        if(prev.code/4==turn && k!=W+H-1) {
            bool odd=(r-prev.lap)%2==1;
            int old=prev.code%4;
            require(odd==(old==d));
            if(odd) {
                bool plus=old%2 ? (old==1?x>0:x<=0) : (old==0?y>=0:y< -1);
                l.hits.push_back({r,plus?cell:-cell,prev.lap,l.prior,sites,time});
            }
        }
        prev.code=turn*4+d; prev.lap=r;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        ++time;
        if(x==0 && y==0 && h==0) ++r;
    }
    void report(int area,std::ostream& events) {
        int V=0,n=0,offers=0;
        for(int k=0;k<2*W;++k) {
            auto& l=lines[k];
            int score=0,high=l.sites/8;
            std::vector<int> use(W),previous(W,-1);
            for(size_t i=0,e;i<l.hits.size();i=e) {
                const int j=l.hits[i].lap;
                int p=0,q=0,old=0;
                for(e=i;e<l.hits.size() && l.hits[e].lap==j;++e) {
                    auto u=l.hits[e];
                    if(u.cell<0) ++q;
                    else {++p; old+=u.opened<u.contact;}
                }
                if(score==high && old>q) {
                    V+=old-q; ++n; offers+=old;
                    for(size_t h=i;h<e;++h) {
                        auto u=l.hits[h];
                        if(u.cell<0 || u.opened==u.contact) continue;
                        int id=k<W?u.cell/W:u.cell%W;
                        int added=previous[id]<0?-1:u.seen-previous[id];
                        previous[id]=u.seen;
                        auto site=last[u.cell];
                        int load=++use[id];
                        require(load<=site.returns && 2*load<=site.reads && j-u.opened>=3);
                        events<<area<<','<<j<<','<<(k<W?'x':'y')<<','<<k%W-H<<','<<q
                              <<','<<old-q<<','<<u.opened<<','<<u.contact<<','<<u.cell%W-H
                              <<','<<u.cell/W-H<<','<<site.reads<<','<<load<<','<<added
                              <<','<<site.returns<<','<<u.tick<<','<<u.seen<<'\n';
                    }
                }
                score+=p-q;
                high=std::max(high,score);
            }
        }
        std::cout<<area<<','<<sites<<','<<V<<','<<n<<','<<offers<<'\n';
    }
};
// Find two cases outside the archived tapes by area alone on
// an independently initialized board, using the positive-y-down layout.
void stress(int target,Clock opening,Clock closing,std::ostream& events) {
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
        require(j+1==opening);
        Audit a(c%W-H,H-c/W,h,j+1);
        while(board[c]) {
            require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
            auto& v=board[c];
            h=(h+(v<3?3:1))%4;
            a.read(h);
            v=v%4+1;
            c+=jump[h];
            ++j;
        }
        require(j+1==closing);
        a.report(m,events);
        return;
    }
}
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    std::ofstream events;
    events.exceptions(std::ios::failbit|std::ios::badbit);
    events.open(std::string(argv[2])+"/offers.csv");
    events<<"area,piece,axis,coordinate,inward,demand,opening,contact,x,y,reads,occurrence,added,reentries,clock,seen\n";
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,sites,V,events,offers\n";
    while(file>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir+"/"+std::to_string(key)+".bin",std::ios::binary);
        Audit check(x,y,h,a);
        for(Clock j=a;j<b;j++) check.read(tape.get());
        require(tape.get()==-1);
        check.report(m,events);
        ++n;
    }
    require(n==4);
    std::cout.flush();
    stress(204,3841,4091,events);
    stress(1434966,9340743729ULL,9346843321ULL,events);
    events.close();
    require(bool(std::cout.flush()));
}
