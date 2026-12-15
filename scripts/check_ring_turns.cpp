// Reconstruct the component and the trips independently from a direction stream.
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

struct Audit {
    int x,y,h;
    Clock a;
    std::vector<int> path,counts=std::vector<int>(W*W);
    std::vector<unsigned char> kind=std::vector<unsigned char>(W*W);
    std::vector<unsigned char> last=std::vector<unsigned char>(W*W);
    Audit(int x0,int y0,int h0,Clock start):x(x0),y(y0),h(h0),a(start) {}
    void read(int d) {
        require(0<=d && d<4 && std::abs(x)<H-1 && std::abs(y)<H-1);
        int c=(y+H)*W+x+H,turn=(d-h+4)%4;
        require(turn%2==1);
        if(counts[c]>=2) require((last[c]/4)%4+turn==4);
        last[c]=last[c]*4+turn;
        ++counts[c]; path.push_back(c);
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
    }
    void report(int area,std::ostream& events) {
        if(area==64) {require(path.size()==799); return;}
        const int center=H*W+H;
        require(counts[center]>32);
        std::vector<int> stack{center};
        kind[center]=1;
        int component=0;
        while(!stack.empty()) {
            int c=stack.back(); stack.pop_back();
            ++component;
            for(int d:{W,1,-W,-1}) if(!kind[c+d] && counts[c+d]>32) {
                kind[c+d]=1; stack.push_back(c+d);
            }
        }
        int ring[4]={};
        for(int layer=2;layer<=3;++layer) for(int c:path) {
            if(kind[c] || counts[c]>32) continue;
            for(int d:{W,1,-W,-1}) if(kind[c+d]==layer-1) {
                kind[c]=layer; ++ring[layer]; break;
            }
        }
        std::vector<int> clocks;
        for(int i=0;i<int(path.size());++i) if(kind[path[i]]==1) clocks.push_back(i);
        int backs=0,lateral=0,deep=0,remote=0,direct=0;
        for(size_t j=1;j<clocks.size();++j) {
            int start=clocks[j-1],stop=clocks[j];
            if(start+1==stop) continue;
            require(kind[path[start+1]]==2 && kind[path[stop-1]]==2);
            int first=stop;
            bool far=false;
            for(int t=start+1;t<stop;++t) {
                int k=kind[path[t]];
                if(k==3) {first=std::min(first,t);}
                far|=k==0 && counts[path[t]]>32;
            }
            if(stop-start==2) ++backs;
            else if(first<stop) ++deep;
            else if(far) ++remote;
            else ++lateral;
            direct+=first<stop && first==start+2;
            if(area==3830724 || area==1166318 || area==2398142) {
                events<<area<<','<<a+start<<','<<a+stop;
                // Only B sites before the first or after the last S site.
                int t=start+1;
                while(t<stop && kind[path[t]]==2) ++t;
                int u=stop-1;
                while(u>start && kind[path[u]]==2) --u;
                for(int z:{t,u}) {
                    if(kind[path[z]]!=3) events<<",0,0,0";
                    else events<<','<<a+z<<','<<path[z]%W-H<<','<<path[z]/W-H;
                }
                events<<'\n';
            }
        }
        int unfinished=clocks.back()+1<int(path.size());
        if(unfinished && clocks.back()+2<int(path.size()) && kind[path[clocks.back()+2]]==3)
            ++direct;
        std::cout<<area<<','<<a<<','<<a+path.size()<<','<<component<<','<<ring[2]<<','
                 <<ring[3]<<','<<backs<<','<<lateral<<','<<deep<<','<<remote<<','
                 <<unfinished<<','<<direct<<'\n';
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
    events<<"area,start,stop,first,fx,fy,last,lx,ly\n";
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,opening,closing,component,B,outer,instant,lateral,deep,foreign,unfinished,direct\n";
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
    stress({{298634,639922907,640298954},
            {1166318,6597183421ULL,6598499005ULL},
            {1434966,9340743729ULL,9346843321ULL},
            {2398142,22511609121ULL,22512129742ULL},
            {3830724,50136320123ULL,50137015626ULL},
            {3890988,51491338578ULL,51511044506ULL}},events);
    events.close();
    require(bool(std::cout.flush()));
}
