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
#define require(ok) do { if(!(ok)) throw std::runtime_error("record mismatch: " #ok); } while(false)

struct Match { int lap,cell,opened,contact,from,to; };
struct Line { int sites=0,recent=-1,prior=-1; std::vector<Match> hits; };
struct Site { int lap=-1,reads=0,prev=-1; unsigned char code=0,mask=0; };
struct Audit {
    std::vector<Site> last=std::vector<Site>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    Clock time;
    std::vector<int> path,starts{0};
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
        if(prev.code/4==turn && k!=W+H-1) {
            bool odd=(r-prev.lap)%2==1;
            int old=prev.code%4;
            require(odd==(old==d));
            if(odd) {
                bool plus=old%2 ? (old==1?x>0:x<=0) : (old==0?y>=0:y< -1);
                l.hits.push_back({r,plus?cell:-cell,prev.lap,l.prior,prev.prev,int(path.size())});
            }
        }
        prev.prev=int(path.size()); path.push_back(cell);
        prev.code=turn*4+d; prev.lap=r;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        ++time;
        if(x==0 && y==0 && h==0) {++r; starts.push_back(int(path.size()));}
    }
    void report(int area,std::ostream& events) {
        int units=0,groups=0,offers=0,lo=0,hi=0,lit=0,external=0;
        std::vector<int> lights{0},delta(path.size()+1),gain(starts.size());
        std::vector<unsigned> mask(starts.size());
        lights.reserve(path.size()+1);
        for(int c:path) lights.push_back(lights.back()+(last[c].reads<=32));
        starts.push_back(int(path.size()));
        // Flood-fill the heavy origin component without consulting any matches.
        std::vector<int> queue;
        if(last[H*W+H].reads>32) {
            queue.push_back(H*W+H);
            last[H*W+H].mask=16;
        }
        for(size_t b=0;b<queue.size();++b) {
            int c=queue[b];
            require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
            for(int d:{W,1,-W,-1}) {
                auto& u=last[c+d];
                if(u.mask || !u.reads) continue;
                if(u.reads>32) {queue.push_back(c+d); u.mask=16;}
                else u.mask=u.reads>=7?32:64;
            }
        }
        Clock a=time-path.size();
        for(auto& l:lines) {
            int score=0,high=l.sites/8;
            for(size_t i=0,e;i<l.hits.size();i=e) {
                const int j=l.hits[i].lap;
                int p=0,q=0;
                std::vector<Match> candidates;
                for(e=i;e<l.hits.size() && l.hits[e].lap==j;++e) {
                    auto u=l.hits[e];
                    if(u.cell<0) {++q; continue;}
                    ++p;
                    if(u.opened<u.contact && last[u.cell].reads>32) candidates.push_back(u);
                }
                int h=int(candidates.size());
                if(score==high && h>q) {
                    units+=h-q; ++groups; offers+=h;
                    gain[j]+=h-q; mask[j]|=1;
                    int dark=0;
                    for(auto u:candidates) {
                        require(u.opened<u.contact && u.contact<j && j-u.opened>=3);
                        mask[u.opened]|=2; mask[u.contact]|=4;
                        ++delta[u.from]; --delta[u.to];
                        int steps=lights[u.to]-lights[u.from];
                        dark+=steps==0;
                        lit+=steps>0;
                        external+=last[u.cell].mask!=16;
                        events<<area<<','<<groups<<','<<h<<','<<q<<','<<u.cell%W-H<<','
                              <<u.cell/W-H<<','<<last[u.cell].reads<<','<<u.opened<<','
                              <<u.contact<<','<<j<<','<<a+u.from<<','<<a+u.to<<','<<steps<<','<<int(last[u.cell].mask==16);
                        if(last[u.cell].mask!=16) require(steps>=2);
                        // Follow the larger count, breaking ties cyclically N,E,S,W.
                        constexpr int shift[]={W,1,-W,-1};
                        for(int side=0;side<4;++side) {
                            int c=u.cell,len=0;
                            while(last[c].reads>32) {
                                require(c>=W && c<W*(W-1) && c%W!=0 && c%W!=W-1);
                                int b=c+shift[side],d=c+shift[(side+1)%4];
                                require(last[c].reads<=2*(last[b].reads+last[d].reads)+6);
                                c=last[b].reads>=last[d].reads?b:d;
                                ++len;
                            }
                            require(last[c].reads>=7);
                            events<<','<<len<<','<<c%W-H<<','<<c/W-H<<','<<last[c].reads;
                        }
                        events<<'\n';
                    }
                    lo+=std::max(0,dark-q);
                    hi+=std::min(dark,h-q);
                }
                score+=p-q;
                high=std::max(high,score);
            }
        }
        int paid=0,width=0,crossings=0;
        int depth=0,active=0,dark=0,visits=0,inside=0;
        for(int j=0;j<int(gain.size());++j) {
            if(gain[j]) {
                ++active;
                int count=lights[starts[j+1]]-lights[starts[j]];
                visits+=count;
                if(!count) dark+=gain[j];
            }
            for(int i=starts[j];i<starts[j+1];++i) {
                depth+=delta[i];
                auto& v=last[path[i]];
                if(v.reads<=32) {
                    if(depth && (v.mask&(32|64))) {
                        ++paid;
                        width=std::max(width,depth);
                        crossings+=depth;
                    }
                    inside+=depth>0;
                    v.mask|=mask[j]|(depth?8:0);
                }
            }
        }
        require(depth==0);
        std::cout<<area<<','<<a<<','<<time<<','<<sites<<','<<units<<','<<groups<<','<<offers
                 <<','<<active<<','<<dark<<','<<visits<<','<<inside<<','<<lo<<','<<hi;
        int hist[128]={},covered=0;
        for(auto& v:last) if(v.reads>0 && v.reads<=32) ++hist[v.mask];
        for(int flags:{0,1,2,3,7,8,15,32,40,47}) {
            int count=0;
            for(int m=0;m<128;++m) if(!flags || (m&flags)) count+=hist[m];
            std::cout<<','<<count;
        }
        for(int m=0;m<128;++m) if((m&8) && (m&96)) covered+=hist[m];
        if(units) require(last[H*W+H].reads>32 && lit+external<=crossings &&
                          crossings<=width*paid && paid<=32*covered);
        std::cout<<','<<lit<<','<<external<<','<<covered<<','<<paid<<','<<width<<','<<crossings<<'\n';
    }
};
// Find additional cases outside the archived tapes by area alone on
// an independently initialized board, using the positive-y-down layout.
struct Window {int area; Clock first,last;};
void stress(const std::vector<Window>& windows,std::ostream& events) {
    std::vector<unsigned char> board(W*W);
    constexpr int jump[4]={-W,1,W,-1};
    int c=W*H+H,h=0,m=0;
    size_t next=0;
    for(Clock j=0;next<windows.size();++j) {
        auto [target,opening,closing]=windows[next];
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
        ++next;
        // j+1 is the next discovery clock, reached by the outer increment.
    }
}
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    std::ofstream events;
    events.exceptions(std::ios::failbit|std::ios::badbit);
    events.open(argv[2]);
    events<<"area,group,h,q,x,y,reads,opening,contact,closing,from,to,light_visits,core";
    for(auto s:{"ne","se","sw","nw"}) events<<','<<s<<"_len,"<<s<<"_x,"<<s<<"_y,"<<s<<"_reads";
    events<<'\n';
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,opening,closing,sites,H,groups,offers,active,dark,light_visits,interval_visits,empty_min,empty_max,sites32,close,open,both,three,excursion,union,medium,with_rim,hull_rim,lit,external,covered,paid,width,crossings\n";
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
    stress({{204,3841,4091},
            {298634,639922907,640298954},
            {1166318,6597183421ULL,6598499005ULL},
            {1434966,9340743729ULL,9346843321ULL},
            {2398142,22511609121ULL,22512129742ULL},
            {3830724,50136320123ULL,50137015626ULL},
            {3890988,51491338578ULL,51511044506ULL}},events);
    events.close();
    require(bool(std::cout.flush()));
}
