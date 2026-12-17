// Independent diagnostic for the difficult radii. Reconstruct the visible
// sites from two phase snapshots. No history bits or edge counters enter
// that reconstruction. The second walk uses right-turn flags for pairing.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U=std::uint64_t;
constexpr int W=8192,M=W/2,home=W*M+M,delta[]={-W,1,W,-1};
using Board=std::vector<unsigned char>;
void require(bool ok) { if(!ok) throw std::runtime_error("radial snapshot mismatch"); }
int radius(int c) { return std::abs(c%W-M)+std::abs(M-c/W+1); }

// Scan to the right and down. At the input axis subtract the opening
// position and add the closing position. Neither heading is needed.
Board recover(const Board& a,const Board& b,int start,int stop) {
    Board seen(W*W);
    std::array<int,W> last{};
    for(int i=1;i<W-1;++i) {
        int prev=0;
        for(int j=1;j<W-1;++j) {
            int c=i*W+j,change=(b[c]-a[c]+4)%4;
            int boundary=(c==stop)-(c==start);
            bool odd=(i+j)%2;
            int east=(change+8+(odd?boundary:0)-prev)%4;
            int south=(change+8+(odd?0:boundary)-last[j])%4;
            if(c!=stop && (prev || last[j] || east || south)) seen[c]=1;
            prev=east;last[j]=south;
        }
        require(!prev);
    }
    for(int v:last) require(!v);
    return seen;
}

struct Walk {
    U t=0;
    int p=home,h=0,m=0;
    Board phase=Board(W*W);
    Walk(const std::string& file) {
        for(int i=0;i<W;++i)
            phase[i]=phase[W*(W-1)+i]=phase[W*i]=phase[W*i+W-1]=255;
        if(file=="blank") return;
        std::ifstream stream(file,std::ios::binary);
        std::string rule;
        int x,y,width;
        U returns;
        require(bool(stream>>rule>>t>>m>>x>>y>>h>>returns>>width));
        require(width==W && rule=="LLRR" && stream.get()=='\n');
        p=home+x-y*W;
        for(int i=0;i<W;++i) {
            std::array<unsigned char,W> row;
            stream.read(reinterpret_cast<char*>(row.data()),W);
            require(stream.gcount()==W);
            for(int j=0;j<W;++j) {
                if(i==0 || j==0 || j==W-1 || i==W-1) {require(row[j]==128);continue;}
                phase[(W-i)*W+j]=row[j]?1+row[j]%4:0;
            }
        }
        require(!phase[p] && stream.get()==-1);
    }
    int advance() {
        auto& cell=phase[p];
        require(cell<5);
        if(!cell) {++m;cell=1;}
        int turn=cell<=2?3:1;
        h=(h+turn)%4;cell=1+cell%4;
        p+=delta[h];++t;
        return turn;
    }
    void inspect(int area) {
        require(area>m);
        while(m<area) advance();
        U open=t;
        auto old=phase;
        int start=p;
        std::vector<unsigned> counts(W*W);
        Board last(W*W);
        std::vector<int> pairs,sites(2*W),net(2*W),centre(2*W);
        auto key=[](int c,int d) { return d%2?c%W:W+c/W; };
        while(phase[p]) {
            int x=p,r=advance(),tag=4*r+h;
            if(!counts[x]++) ++sites[key(x,h)];
            if(last[x]==tag) pairs.push_back(4*x+h);
            last[x]=tag;
        }
        auto seen=recover(old,phase,start,p);
        std::map<int,std::array<int,5>> rows;
        for(int v:pairs) {
            int x=v/4,d=v%4,k=key(x,d);
            if(k==W+M+1) continue;
            bool out=d==0?x/W<=M:d==1?x%W>M:d==2?x/W>M+1:x%W<=M;
            net[k]+=out?1:-1;
            int band=sites[k]/8;
            if(net[k]-band>centre[k]) {++centre[k];++rows[radius(x+delta[d])][0];}
            if(net[k]+band<centre[k]) --centre[k];
        }
        for(int x=0;x<W*W;++x) {
            if(!counts[x]) {require(!seen[x]);continue;}
            auto& row=rows[radius(x)];
            ++row[1];row[2]+=counts[x]<=32;
            row[3]+=counts[x]%4!=0;row[4]+=seen[x];
            require(seen[x] || (counts[x]%4==0 && counts[x]>=8));
        }
        for(auto& [j,row]:rows) {
            std::cout<<area<<','<<j;
            for(int n:row) std::cout<<','<<n;
            std::cout<<'\n';
        }
        std::cerr<<area<<' '<<open<<' '<<t<<'\n';
    }
};
}
int main(int argc,char** argv) {
    require(argc>=3);
    Walk walk(argv[1]);
    std::cout<<"area,radius,clips,sites,light,phase,visible\n";
    for(int i=2;i<argc;++i) walk.inspect(std::stoi(argv[i]));
    require(bool(std::cout.flush()));
}
