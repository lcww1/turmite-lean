// A separate blank walker using physical LLRR phases only. Enumerate
// discovery gaps where completed off-gate south pairs exceed the gate
// budget, without lap parity, mirror counts or external clock inputs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc,char**argv) {
    if(argc!=2) throw std::runtime_error("phase-check STEPS");
    using Time=std::uint64_t;
    const Time limit=std::stoull(argv[1]);
    constexpr int N=8192,M=N/2;
    // North decreases the array row. The gate is directly below the centre.
    constexpr int home=M*N+M, gate=home+N;
    std::vector<unsigned char> grid(N*N);
    std::vector<Time> pending(N);
    const int move[4]={-N,1,N,-1};
    const int turn[5]={0,3,3,1,1};
    for(int i=0;i<N;++i)
        grid[i]=grid[N*(N-1)+i]=grid[i*N]=grid[i*N+N-1]=5;
    Time start=0;
    int cell=home,head=0,area=0,r=0,d=0,q=0,g=0;
    std::cout<<"opening,closing,area,returns,gate_south,north_pairs,Q,budget\n";
    for(Time t=0;t<limit;++t) {
        int symbol=grid[cell];
        if(!symbol) {
            int budget=std::min(r/2,(r+1-d)/2);
            if(q>budget) {
                std::cout<<start<<','<<t<<','<<area<<','<<r<<','<<d<<','<<g<<','<<q<<','<<budget<<'\n';
                std::cout.flush();
            }
            ++area;
            start=t+1;
            r=d=q=g=0;
            symbol=1;
        }
        if(symbol==5) throw std::runtime_error("walk outside guard");
        head=(head+turn[symbol])%4;
        grid[cell]=symbol%4+1;
        if(cell/N==M+1 && head%2==0 && t>=start) {
            if(cell==gate) {
                r+=head==0;
                d+=head==2;
            } else if(head!=2) throw std::runtime_error("north off gate");
            Time& open=pending[cell%N];
            if(symbol%2) open=4*t+head;
            else if(open>=4*start && open%4==unsigned(head)) {
                if(head==2) ++q;
                else ++g;
            }
        }
        cell+=move[head];
    }
    std::cerr<<"steps="<<limit<<" area="<<area<<" unfinished="<<limit-start<<'\n';
}
