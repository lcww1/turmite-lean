// Separate blank replay. North decreases the board index. Store a
// low-bit-first right-turn flag per move and no rotor phases.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc,char** argv) {
    constexpr int w=8192, half=w/2, jump[]={-w,1,w,-1};
    using Clock=std::uint64_t;
    auto need=[](bool ok) {if(!ok) throw std::runtime_error("tape check failed");};
    need(argc==3);
    std::ifstream rows(argv[1]);
    std::string line;
    need(bool(std::getline(rows,line)) && line.find("area,opening,closing,H,U,")==0);
    std::ofstream tape;
    tape.exceptions(std::ios::badbit|std::ios::failbit);
    tape.open(argv[2],std::ios::binary);
    std::vector<unsigned char> board(w*w);
    for(int i=0;i<w;++i) board[i*w]=board[i*w+w-1]=board[i]=board[w*(w-1)+i]=9;
    int c=w*half+half,h=0,m=0,n=0;
    Clock time=0;
    auto move=[&]() {
        auto& v=board[c];
        need(v<5);
        if(!v) {++m; v=1;}
        const int r=v>2;
        h=(h+(r?1:3))%4;
        v=1+v%4;
        c+=jump[h];
        ++time;
        return r;
    };
    std::cout<<"area,start,stop,x,y,heading,end_x,end_y,end_heading\n";
    while(std::getline(rows,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        int area,H,U;
        Clock begin,end;
        need(bool(in>>area>>begin>>end>>H>>U));
        if(H*H<=U) continue;
        need(m<area);
        while(m<area) move();
        need(time==begin);
        std::cout<<area<<','<<begin<<','<<end<<','<<c%w-half<<','<<half-c/w<<','<<h;
        while(board[c]) {
            unsigned char bits=0;
            for(int i=0;i<8 && board[c];++i) bits|=move()<<i;
            tape.put(static_cast<char>(bits));
        }
        need(time==end);
        std::cout<<','<<c%w-half<<','<<half-c/w<<','<<h<<'\n';
        ++n;
    }
    tape.close();
    need(n==719 && rows.eof() && bool(std::cout.flush()));
}
