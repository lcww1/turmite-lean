// Matched-turn-fraction pilot. Direct square-grid walk with a checked boundary.
// c++ -std=c++17 -O3 pilot.cpp -o pilot && ./pilot > pilot.csv
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int S=4096, A=(S/2)*S+S/2, B=A+1;
constexpr int step[4]={-S,1,S,-1};
constexpr int corner[4]={A,B,B+S,A+S};
int catalogue(const string& w){
    // (x,y)=(visits to A,visits to B), from section 2.
    int total=0;
    for(int i=0;i<(int)w.size();++i)
    for(int j=0;j<(int)w.size();++j){
        bool a=(i%2==0), b=(j%2==0);
        if(w[i]=='R' && w[j]=='R') total++;
        if(w[i]=='R' && w[j]=='L') total+=1+a+b+(a&&b);
        if(w[i]=='L' && w[j]=='R') total+=1+a+(a&&b);
        if(w[i]=='L' && w[j]=='L') total+=1+a+((i+j)%2==0)+(a&&b);
    }
    return total;
}
void run(string w) {
    const int n=(int)w.size();
    assert(n>2 && n%2==0 && n<=16);
    for(int i=0;i<n;i+=2) assert(w[i]==w[i+1]);
    vector<uint8_t> g(S*S,0),seen(S*S,0),traj(n*n*9,0);
    array<uint32_t,4> hits{};
    int cell=A,d=0,distinct=0,lo=S,hi=-1,left=S,right=-1,num=0;
    int i=0,j=0;
    long long next=1000000,last=0;
    for(long long t=0;t<=1000000000LL;t++){
        bool ret=(cell==A&&d==0);
        if(t>0&&ret){
            int x=(g[A]-i+n)%n, y=(g[B]-j+n)%n;
            assert(1<=x && x<=2 && y<=2 && (x!=2||i%2==0) && (y!=2||j%2==0));
            int ix=((i*n+j)*3+x)*3+y;
            if(!traj[ix]){traj[ix]=1;num++;last=t;}
            i=g[A];j=g[B];
        }
        if(t==next){
            cout<<w<<','<<t;
            for(auto v:hits) cout<<','<<v;
            cout<<','<<(hits[0]+hits[1]+hits[2]+hits[3])<<','<<distinct<<','<<num<<','<<catalogue(w)<<','<<last<<','<<right-left+1<<','<<hi-lo+1<<endl;
            next*=10;
            if(t==1000000000LL) break;
        }
        if(cell==corner[d]) hits[d]++;
        if(!seen[cell]){
            int x=cell%S,y=cell/S;
            if(x==0||x==S-1||y==0||y==S-1){cerr<<w<<" hit guard at "<<t<<endl;return;}
            left=min(left,x);right=max(right,x);lo=min(lo,y);hi=max(hi,y);
            distinct++;seen[cell]=1;
        }
        int c=g[cell];
        g[cell]=(c+1==n?0:c+1);
        d=(d+(w[c]=='R'?1:3))&3;
        cell+=step[d];
    }
}
int main(){
    cout<<"rule,moves,N,E,S,W,home,distinct_cells,signatures,catalogue,last_new_signature_return,width,height"<<endl;
    for(const char* w:{"RRRRLL","RRLLRR","LLRRRR","RRRRRRLLRRLL","RRRRLLRRRRLL","RRRRRRRRLLLL","RRRRLLLLLL","RRLLRRLLLL","RRLLLL"}) run(w);
}
