// Direction-only audit. Infer aligned pairs from equal consecutive
// turns and exits at the site. Use the archived tapes and two independently located gaps.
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

struct Match { int lap,cell,opened; };
struct Line { int sites=0; std::vector<Match> hits; };
struct Site { int lap=-1,prior=-1; unsigned char code=0; };
// Latest strictly higher score partitions the earlier boundaries.
// Keep the minimum score after it, excluding boundary zero.
struct History {
    std::vector<std::pair<int,int>> stack;
    int minimum_cap(int value) {
        int low=value;
        while(!stack.empty() && stack.back().first<=value) {
            low=std::min(low,stack.back().second);
            stack.pop_back();
        }
        stack.emplace_back(value,low);
        return value-low+1;
    }
};

struct Audit {
    std::vector<Site> last=std::vector<Site>(W*W);
    std::vector<Line> lines=std::vector<Line>(2*W);
    Clock time;
    int x,y,h,r=0;
    Audit(int x0,int y0,int h0,Clock a):time(a),x(x0),y(y0),h(h0) {}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H && std::abs(y)<H);
        int turn=(d-h+4)%4,cell=(H+y)*W+H+x;
        require(turn%2==1);
        int k=d%2?H+x:W+H+y;
        auto& l=lines[k];
        auto& prev=last[cell];
        if(!prev.code) ++l.sites;
        bool inward=d%2 ? (d==1?x<=0:x>0) : (d==0?y< -1:y>=0);
        if(prev.code==turn*4+d && k!=W+H-1) {
            require(prev.lap<r && (r-prev.lap)%2==1);
            l.hits.push_back({r,inward?-cell:cell,prev.lap});
        }
        prev.code=turn*4+d; prev.lap=r;
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
        ++time;
        if(x==0 && y==0 && h==0) ++r;
    }
    void report(int area,std::ostream& events,std::ostream& depths) {
        int a=0,b=0,n=0,seed=0,tie=0,next=0,wait=0,balanced=0,runs=0,longest=0,largest=0;
        int outward=0,inward=0,reused=0,forced=0;
        std::array<int,9> surplus{};
        for(int k=0;k<2*W;++k) {
            const auto& l=lines[k];
            if(l.hits.empty()) continue;
            History past;
            const int toll=l.sites/8,coord=(k%W)-H;
            const char axis=k<W?'x':'y';
            std::array<int,9> caps{toll,2*toll,3*toll,4*toll,
                (l.sites+3)/4,(3*l.sites+7)/8,l.sites/2,(l.sites+1)/2,l.sites};
            int score=0,high=toll,prev=-1,record=-1,flat=0,begin=-1,len=0,gain=0,need=0;
            int worst=-1,deficit=0,drift=0;
            for(size_t i=0,e;i<l.hits.size();i=e) {
                const int lap=l.hits[i].lap;
                int p=0,q=0;
                for(e=i;e<l.hits.size() && l.hits[e].lap==lap;++e) {
                    if(l.hits[e].cell>0) ++p; else ++q;
                }
                // Between two nonempty pieces the score stays fixed.
                const int cap=lap==0 ? 0 : past.minimum_cap(score);
                if(p>q && score<high) {
                    for(size_t j=0;j<caps.size();++j)
                        if(caps[j]<cap) surplus[j]+=p-q;
                    if(cap>need) {need=cap; worst=lap; deficit=high-score; drift=p-q;}
                }
                if(p>q && score==high) {
                    int g=p-q,old=0,carry=0;
                    ++n; a+=g; outward+=p; inward+=q;
                    if(!len) {++runs; begin=lap;}
                    largest=std::max(largest,gain+=g);
                    longest=std::max(longest,++len);
                    if(prev<0) seed+=g;
                    else if(record!=prev) tie+=g;
                    else if(record==lap-1) next+=g;
                    else {wait+=g; if(flat) balanced+=g;}
                    for(size_t j=i;j<e;++j) {
                        auto u=l.hits[j];
                        if(u.cell<0) continue;
                        auto& v=last[u.cell].prior;
                        require(v<u.opened && u.opened<lap);
                        old+=v>=begin;
                        carry+=u.opened<=prev;
                        v=lap;
                    }
                    reused+=old; forced+=std::max(0,old-q);
                    if(area==2538664)
                        events<<lap<<','<<axis<<','<<coord<<','<<score<<','<<p<<','<<q<<','
                              <<prev<<','<<record<<','<<flat<<','<<begin<<','<<old<<','<<carry<<'\n';
                } else b+=std::max(0,score+p-q-high);
                score+=p-q;
                if(score>high) {record=lap; high=score;}
                if(score<high) len=gain=0;
                if(p!=q) {prev=lap; flat=0;} else ++flat;
            }
            if(area==204 && need>(l.sites+1)/2) {
                std::cerr<<axis<<'='<<coord<<" sites="<<l.sites<<" returns="<<r<<" matches";
                for(auto u:l.hits) std::cerr<<' '<<u.lap<<(u.cell>0?'+':'-');
                std::cerr<<'\n';
            }
            if(need>0)
                depths<<area<<','<<axis<<','<<coord<<','<<l.sites<<','<<need<<','
                      <<worst<<','<<deficit<<','<<drift<<'\n';
        }
        std::cout<<area<<','<<n<<','<<a<<','<<b<<','<<seed<<','<<tie<<','<<next<<','<<wait
                 <<','<<balanced<<','<<runs<<','<<longest<<','<<largest<<','<<outward
                 <<','<<inward<<','<<reused<<','<<forced;
        for(auto x:surplus) std::cout<<','<<a+x;
        std::cout<<'\n';
    }
};
// Find two cases outside the archived tapes by area alone on
// an independently initialized board, using the positive-y-down layout.
void stress(int target,Clock opening,Clock closing,std::ostream& events,std::ostream& depths) {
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
        a.report(m,events,depths);
        return;
    }
}
}
int main(int argc,char** argv) {
    require(argc==3);
    std::string dir=argv[1];
    std::ifstream file(dir+"/windows.txt");
    std::ofstream depths,events;
    for(auto f:{&depths,&events}) f->exceptions(std::ios::failbit|std::ios::badbit);
    depths.open(std::string(argv[2])+"/depths.csv");
    events.open(std::string(argv[2])+"/events.csv");
    depths<<"area,axis,coordinate,sites,least,piece,deficit,rise\n";
    events<<"piece,axis,coordinate,entry,outward,inward,last_change,last_record,balanced,first,old,carried\n";
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,at_high,A,B,seed,tie,adjacent,delayed,balanced,runs,max_length,"
                "max_gain,outward,inward,reused,forced,cap1,cap2,cap3,cap4,quarter,three_eighths,floor_half,half,full\n";
    while(file>>key>>a>>b>>m>>x>>y>>h) {
        std::ifstream tape(dir+"/"+std::to_string(key)+".bin",std::ios::binary);
        Audit check(x,y,h,a);
        for(Clock j=a;j<b;j++) check.read(tape.get());
        require(tape.get()==-1);
        check.report(m,events,depths);
        ++n;
    }
    require(n==4);
    std::cout.flush();
    stress(204,3841,4091,events,depths);
    stress(1434966,9340743729ULL,9346843321ULL,events,depths);
    depths.close();
    events.close();
    require(bool(std::cout.flush()));
}
