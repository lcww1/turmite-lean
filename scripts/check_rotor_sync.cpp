// Recover the read phases from observed turns, independently of the phase scan.
// The first two turns of a light boundary site fix its starting phase.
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
    std::vector<unsigned char> turnWord;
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
        turnWord.push_back(turn==1); ++counts[c]; path.push_back(c);
        x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
    }
    void report(int area,std::ostream& events) {
        if(area==64) {require(path.size()==799); return;}
        const int center=H*W+H;
        require(counts[center]>32);
        std::vector<int> stack{center};
        kind[center]=1;

        while(!stack.empty()) {
            int c=stack.back(); stack.pop_back();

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
        const int n=int(path.size());
        std::vector<int> firsts;
        for(int i=0;i<n;++i) {
            int c=path[i];
            if(kind[c]!=2) continue;
            if(counts[c]>0) {firsts.push_back(c); counts[c]=0;}
            if(counts[c]==0) last[c]=2*turnWord[i];
            if(counts[c]==-1) last[c]+=turnWord[i]!=last[c]/2;
            --counts[c];
        }
        for(int c:firsts) {require(-counts[c]>=2); counts[c]=0;}
        int edges=0,legs=0,direct=0,mid=0,distinct=0,completed=0;
        std::vector<int> touched;
        int core=-1,close=0;
        std::vector<unsigned char> phases(n);
        for(int i=0;i<n;++i) if(kind[path[i]]==2) {
            int c=path[i];
            phases[i]=(last[c]+counts[c])%4;
            require(phases[i]/2==turnWord[i]);
            ++counts[c];
        }
        for(int c:firsts) counts[c]=0;
        for(int i=0;i<n;++i) {
            int c=path[i];
            if(kind[c]==1) {core=i; continue;}
            if(kind[c]!=2) continue;
            if(i>=close) {
                close=i+1;
                while(close<n && kind[path[close]]!=1) ++close;
            }
            int v=-counts[c]--;
            bool complete=core>=0 && close<n;
            if(!i || i+1>=n) continue;
            int b=path[i-1],f=path[i+1];
            if((kind[b]==1 && kind[f]==3) || (kind[b]==3 && kind[f]==1)) {
                int z=kind[b]==3?b:f;
                if(complete) {touched.push_back(z); last[z]=0;}
            }
            if(i+2>=n || kind[f]!=2) continue;
            ++edges;
            int u=path[i+2],leg=(kind[b]==1 && kind[u]==3)-(kind[b]==3 && kind[u]==1);
            if(leg) {
                ++legs;
                require(turnWord[i]!=turnWord[i+1]);
                if(complete) {
                    ++completed;
                    int z=leg==1?u:b;
                    touched.push_back(z); last[z]=0;
                }
            }
            if((area==657754 && c%W-H==10 && c/W-H==38 && f==c-1) ||
               (area==1398688 && c%W-H==14 && c/W-H==23 && f==c+W)) {
                int d=f==c-1?3:0;
                int l=d==3?-W:-1;
                events<<area<<','<<a+i<<','<<c%W-H<<','<<c/W-H<<','<<d<<','<<v<<','
                      <<-counts[f]<<','<<int(phases[i])<<','<<int(phases[i+1])<<','<<leg<<','
                      <<(core<0?0:a+core)<<','<<(close==n?0:a+close)<<','
                      <<int(kind[c+l])<<','<<int(kind[f+l])<<','
                      <<int(kind[c-l])<<','<<int(kind[f-l])<<'\n';
            }
            if(area==3830724 || area==1166318 || area==2398142) {
                int d=f>c?(f-c==1?1:0):(c-f==1?3:2);
                events<<area<<','<<a+i<<','<<c%W-H<<','<<c/W-H<<','<<d<<','<<v<<','
                      <<-counts[f]<<','<<int(phases[i])<<','<<int(phases[i+1])<<','<<leg<<','
                      <<(core<0?0:a+core)<<','<<(close==n?0:a+close)<<'\n';
            }
        }
        for(int c:firsts) counts[c]=0;
        for(int i=0;i<n;++i) if(kind[path[i]]==1) {core=i; break;}
        int lastCore=n;
        for(int i=n-1;i>=0;--i) if(kind[path[i]]==1) {lastCore=i; break;}
        for(int i=core;i<=lastCore;++i) {
            if(kind[path[i]]!=3) continue;
            for(int dir:{-1,1}) {
                int j=i+dir;
                if(kind[path[j]]!=2) continue;
                int len=1;
                while(kind[path[j]]==2 && len<=2) {j+=dir; ++len;}
                if(kind[path[j]]==1 && len<=3) last[path[i]]|=len==2?1:2;
            }
        }
        for(int z:touched) {
            if(!last[z]) continue;
            ++distinct;
            direct+=bool(last[z]&1); mid+=bool(last[z]&2);
            last[z]=0;
        }
        std::cout<<area<<','<<a<<','<<a+n<<','<<ring[2]<<','<<ring[3]<<','<<edges<<','
                 <<legs<<','<<completed<<','<<direct<<','<<mid<<','<<distinct<<'\n';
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
    if(dir=="--folds") {
        events<<"area,clock,x,y,d,vx,vy,px,py,leg,start,stop,x_left,y_left,x_right,y_right\n";
        std::cout<<"area,opening,closing,B,outer,visits,legs,complete,direct,middle,short_sites\n";
        stress({{657754,2471304282ULL,2472790589ULL},
                {1398688,8972006166ULL,8973753294ULL}},events);
        events.close();
        require(bool(std::cout.flush()));
        return 0;
    }
    events<<"area,clock,x,y,d,vx,vy,px,py,leg,start,stop\n";
    Clock key,a,b;
    int m,x,y,h,n=0;
    std::cout<<"area,opening,closing,B,outer,visits,legs,complete,direct,middle,short_sites\n";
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
