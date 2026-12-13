// Separate discovery census. Reconstruct pairs from consecutive equal
// turns on direction tapes without using the opening phases or old clocks.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Tick=std::uint64_t;
constexpr int N=8192,H=N/2;
void require(bool p,const char* msg) { if(!p) throw std::runtime_error(msg); }

struct Line {
    int sites=0,raw=0,score=0,pos=0,neg=0,stamp=0,prev=0,run=0;
    int from=0;
};

struct Audit {
    std::vector<unsigned char> map=std::vector<unsigned char>(N*N);
    std::vector<Line> lines=std::vector<Line>(2*N);
    std::vector<int> touched,active;

    void check(Tick start,int m,int x,int y,int h,const std::vector<unsigned char>& dirs) {
        require(dirs.size()<std::numeric_limits<int>::max(),"interval too long");
        int n=int(dirs.size()),xx=x,yy=y;
        for(auto d:dirs) {
            int c=(H+yy)*N+H+xx;
            if(!map[c]) {
                touched.push_back(c);
                map[c]=1;
                int k=(d%2?H+xx:N+H+yy);
                if(!lines[k].sites++) active.push_back(k);
            }
            xx+=(d==1)-(d==3); yy+=(d==0)-(d==2);
        }
        int rho=std::abs(x)+std::abs(y+1),end=std::abs(xx)+std::abs(yy+1);
        int r=0,south=0,east=0,row=0,sites=0,longest=0,all=0,groups=0,total=0;
        int record=0,first=0,last=0,side=0,stamp=0;
        for(int j=0;j<n;++j) {
            int d=dirs[j],turn=(4+d-h)%4,k=d%2?H+x:N+H+y;
            auto& l=lines[k];
            auto& old=map[(H+y)*N+H+x];
            if(old==1) { ++sites; total=0; }
            bool v=d%2==0;
            if(x==0 && d==1) ++east;
            if(v && y==-1) { ++row; if(!x && d==2) ++south; }
            else {
                int sign=d<2?1:-1;
                l.raw+=sign;
                if(old==4*turn+d) {
                    l.score+=sign;
                    int b=l.sites/8,inc=l.score+l.neg-b-l.pos,dec=l.pos-l.score-b-l.neg;
                    if(inc>0 || dec>0) {
                        require(std::max(inc,dec)==1,"not a unit");
                        l.pos+=inc>0; l.neg+=dec>0;
                        if(total++==0) ++groups;
                        all=std::max(all,total);
                        if(l.stamp!=sites || l.prev!=sign) { l.run=0; l.from=j; }
                        l.prev=sign; l.stamp=sites;
                        if(++l.run>longest) {
                            longest=l.run; first=l.from; last=j; record=k;
                            side=d; stamp=sites;
                        }
                    }
                }
            }
            old=4*turn+d;
            x+=(d==1)-(d==3); y+=(d==0)-(d==2); h=d;
            r+=(!x && !y && !h);
        }
        require(sites==int(touched.size()) && x==xx && y==yy,"direction pass mismatch");
        int E=0,J=0,T=0,Z=0,I=0,O=0,D=0,absTail=0,negative=0;
        for(int k:active) if(k!=N+H-1) {
            auto l=lines[k];
            int pole=k<N?(k<=H?1:-1):(k<N+H-1?1:-1);
            int i=pole==1?l.pos:l.neg, o=pole==1?l.neg:l.pos;
            int z=pole*(l.score-l.pos+l.neg);
            require(std::abs(z)<=l.sites/8,"bad balance");
            I+=i; O+=o; D+=std::max(o-i,0);
            E+=std::max(i,o); J+=l.sites/8;
            T+=pole*(l.raw-2*l.score); Z+=z;
            absTail+=std::abs(l.raw-2*l.score); negative+=std::max(-z,0);
        }
        require(2*E==2*east+row+rho-end-T-2*Z+2*O+2*D,"distance equality");
        std::cout<<start<<','<<start+n<<','<<m<<','<<sites<<','<<r<<','<<south<<','<<E<<','
                 <<J<<','<<rho<<','<<end<<','<<east<<','<<row<<','<<T<<','<<Z<<','<<I<<','<<O
                 <<','<<D<<','<<absTail<<','<<negative<<','<<longest<<','<<all<<','<<groups
                 <<','<<(record<N?'x':'y')<<','<<record%N-H<<','<<"NESW"[side]<<','
                 <<start+first<<','<<start+last<<','<<stamp<<'\n';
        for(auto k:active) lines[k]={};
        for(auto c:touched) map[c]=0;
        touched.clear(); active.clear();
    }
};
}

int main(int argc,char**argv) {
    require(argc==2,"check-overflow STEPS");
    Tick stop=std::stoull(argv[1]),start=0;
    std::vector<unsigned char> board(N*N),dirs;
    for(int i=0;i<N;++i) board[i]=board[N*(N-1)+i]=board[N*i]=board[N*i+N-1]=5;
    const int turn[5]={0,3,3,1,1}, step[4]={-N,1,N,-1};
    int cell=N*H+H,h=0,m=0,opening=0,head=0,small=0,large=0;
    Audit audit;
    std::cout<<"opening,closing,area,sites,returns,gate_south,E,space,start_dist,end_dist,east0,row_reads,"
                "tail,held,inward,outward,opposed,tail_abs,held_negative,largest_quiet_line,"
                "largest_quiet_all,quiet_groups,axis,coordinate,side,first,last,stamp\n";
    for(Tick t=0;t<stop;++t) {
        int s=board[cell];
        if(s==5) throw std::runtime_error("outside guard");
        if(!s) {
            if(m) {
                if(dirs.size()>unsigned(m)) {
                    audit.check(start,m,opening%N-H,H-opening/N,head,dirs);
                    ++large;
                } else ++small;
            }
            ++m; dirs.clear(); start=t+1; s=1;
        }
        h=(h+turn[s])%4;
        board[cell]=s%4+1;
        cell+=step[h];
        if(t<start) { opening=cell; head=h; }
        else dirs.push_back(h);
        if(t+1==50000000000ULL || t+1==stop)
            std::cerr<<"steps="<<t+1<<" area="<<m<<" duration="<<small<<" checked="<<large
                     <<" unfinished="<<dirs.size()<<'\n';
    }
    require(bool(std::cout.flush()),"write failure");
}
