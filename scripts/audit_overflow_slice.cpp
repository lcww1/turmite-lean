// Inspect the long westward run on x=1 in the existing late direction
// tape. Pairs and band balances start at the opening of the whole gap.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <vector>

using Tick=std::uint64_t;
constexpr Tick opening=24802372946ULL,closing=24857712405ULL;
constexpr Tick first=24840069598ULL,after=24841854887ULL;
constexpr int W=8192,H=W/2;
struct Line { int s=0,z=0; };
void require(bool ok) { if(!ok) throw std::runtime_error("slice mismatch"); }

int main(int argc,char** argv) {
    if(argc!=2) throw std::runtime_error("audit-overflow-slice LATE_TAPE");
    std::ifstream f(argv[1],std::ios::binary);
    std::vector<unsigned char> tape(std::istreambuf_iterator<char>(f),{});
    require(tape.size()==closing-opening);
    std::vector<unsigned char> state(W*W);
    std::vector<Line> lines(2*W);
    int x=553,y=-393,h=0;
    auto step=[&](int d){ x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d; };
    for(int d:tape) {
        require(std::abs(x)<H && std::abs(y)<H && d<4);
        auto& v=state[(H+y)*W+H+x];
        if(!v) { ++lines[d%2?H+x:W+H+y].s; v=1; }
        step(d);
    }
    x=553; y=-393; h=0;
    int before=0,touched=0,returns=0,east=0,row=0,inward=0,outward=0,west=0;
    int deltaTail=0,deltaZ=0,drop=0;
    for(Tick t=opening;t<after;++t) {
        int d=tape[t-opening],turn=(4+d-h)%4;
        require(turn==1 || turn==3);
        auto& seen=state[(H+y)*W+x+H];
        auto& line=lines[d%2?H+x:W+H+y];
        bool inside=t>=first;
        if(!inside) before+=seen==1;
        if(inside) {
            require(seen>1);
            touched+=!(seen&32);
            east+=!x && d==1;
            row+=y==-1 && d%2==0;
            if(t==first) drop=std::abs(x)+std::abs(y+1);
        }
        bool charged=false;
        if(y!=-1 || d%2) {
            int sign=(d<2?1:-1)*((d%2?x<=0:y< -1)?1:-1);
            if(inside) deltaTail+=sign;
            if((seen&31)==4*turn+d) {
                int b=line.s/8;
                charged=std::abs(line.z+sign)>b;
                if(!charged) line.z+=sign;
                if(inside) {
                    deltaTail-=2*sign;
                    if(!charged) deltaZ+=sign;
                    else {
                        inward+=sign>0;
                        outward+=sign<0;
                        if(x==1 && d%2) { require(d==3); ++west; }
                    }
                }
            }
        }
        if(t==first || t+1==after) require(charged && x==1 && d==3);
        seen=4*turn+d+(inside?32:0);
        step(d);
        returns+=inside && !x && !y && !h;
    }
    drop-=std::abs(x)+std::abs(y+1);
    require(2*(inward-outward)==2*east+row+drop-deltaTail-2*deltaZ);
    std::cout<<"start="<<first<<" stop="<<after<<" steps="<<after-first<<" prior_sites="<<before
             <<" slice_sites="<<touched<<" new_sites=0 returns="<<returns<<" east0="<<east
             <<" row_reads="<<row<<" distance_drop="<<drop<<" tail_change="<<deltaTail
             <<" held_change="<<deltaZ<<" inward="<<inward<<" outward="<<outward
             <<" west_x1="<<west<<"\n";
}
