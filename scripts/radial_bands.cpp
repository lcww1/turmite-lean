// Second census. North decreases row number. Record pairs from
// consecutive equal turns and equal exits. Check fixed-width bands.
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

    void scan(U stop,int area) {
        std::vector<unsigned> visits(W*W);
        std::vector<int> pairs,active,touched,sites(2*W),net(2*W),centre(2*W);
        auto key=[](int c,int d) { return d%2?c%W:W+c/W; };
        struct Ring { int o=0,s=0,v=0,p=0; };
        std::vector<Ring> rings(W+8);
        int n=0,positive=0;
        std::cout<<"area,opening,closing,O,sites,phase,visible,R,w128,w256,w384,w512,w768,w1024\n";
        std::ofstream blocks("blocks.csv");
        blocks<<"area,band,clips,sites,phase,visible\n";
        std::ofstream scarce("scarce.csv");
        scarce<<"area,radius,clips,sites,phase,visible\n";
        while(t<stop && m<area) {
            require(!phase[p]);advance();
            U begin=t;
            bool back=false;
            while(phase[p] && t<stop) {
                int c=p,r=advance();
                back|=p==home && !h;
                unsigned prev=visits[c],tag=4*r+h;
                if(!prev) {
                    touched.push_back(c);
                    int k=key(c,h);
                    if(!sites[k]++) active.push_back(k);
                }
                if((prev&15)==tag) pairs.push_back(4*c+h);
                // Count all exits and north/east exits modulo four.
                unsigned pos=(((prev>>4)&3)+(h<2))&3;
                visits[c]=(prev&~63u)+64+16*pos+tag;
                require(visits[c]>=64);
            }
            if(phase[p]) break;
            ++n;
            int o=0,peak=0;
            if(back) for(int v:pairs) {
                int c=v/4,d=v%4,k=key(c,d);
                if(k==W+M+1) continue;
                bool out=d==0?c/W<=M:d==1?c%W>M:d==2?c/W>M+1:c%W<=M;
                net[k]+=out?1:-1;
                int b=sites[k]/8;
                if(net[k]-b>centre[k]) {
                    ++centre[k];++o;
                    int j=radius(c+delta[d]);
                    ++rings[j].o;peak=std::max(peak,j);
                }
                if(net[k]+b<centre[k]) --centre[k];
            }
            if(o) {
                int hi=peak,changed=0,visible=0;
                ++positive;
                for(int c:touched) {
                    int j=radius(c);
                    ++rings[j].s;hi=std::max(hi,j);
                    unsigned a=visits[c];
                    if((a>>6)&3) {++changed; ++rings[j].p;}
                    // At an even site only north/south edges enter.
                    // At an odd site only east/west edges enter.
                    int v=((c%W+c/W)%2)?1:0;
                    unsigned neg=visits[c-delta[v]],pos=visits[c+delta[v]];
                    bool seen=((a>>6)&3) || ((a>>4)&3) || ((neg>>4)&3) ||
                        (((pos>>6)-(pos>>4))&3);
                    if(seen) {++visible;++rings[j].v;}
                    else require((a>>6)>=8);
                }
                require(3*peak+2<=2*int(touched.size()));
                std::cout<<m<<','<<begin<<','<<t<<','<<o<<','<<touched.size()
                    <<','<<changed<<','<<visible<<','<<peak;
                bool more=false;
                for(int w:{128,256,384,512,768,1024}) {
                    int tight=1<<30;
                    for(int base=0;base<=peak;base+=w) {
                        Ring f;
                        for(int i=base;i<base+w && i<=peak;++i) f.o+=rings[i].o;
                        if(!f.o) continue;
                        for(int i=std::max(0,base-12);i<base+w-12 && i<=hi;++i) {
                            f.s+=rings[i].s;f.v+=rings[i].v;f.p+=rings[i].p;
                        }
                        tight=std::min(tight,f.v-64*f.o);
                        if(w==512) blocks<<m<<','<<base/512<<','<<f.o<<','<<f.s<<','<<f.p<<','<<f.v<<'\n';
                    }
                    std::cout<<','<<tight;
                    if(w>=512 && tight<0 && m>59300) more=true;
                }
                std::cout<<'\n';
                if(more) for(int j=0;j<=hi;++j) {
                    auto u=rings[j];
                    scarce<<m<<','<<j<<','<<u.o<<','<<u.s<<','<<u.p<<','<<u.v<<'\n';
                }
                std::fill(rings.begin(),rings.begin()+hi+1,Ring{});
            }
            for(auto k:active) {sites[k]=net[k]=centre[k]=0;}
            for(auto c:touched) visits[c]=0;
            pairs.clear();active.clear();touched.clear();
            if(n%100000==0) {std::cout.flush();std::cerr<<m<<' '<<t<<'\n';}
        }
        require(bool(std::cout.flush()) && blocks.flush() && scarce.flush());
        std::cerr<<"end "<<m<<' '<<t<<" complete "<<n<<" positive "<<positive<<'\n';
    }
};
}
int main(int argc,char** argv) {
    require(argc==4);
    Walk s(argv[1]);
    s.scan(std::stoull(argv[2]),std::stoi(argv[3]));
}
