// Plain one-step CPU replay. No starts or counters reset inside the three groups.
#include <array>
#include <cstring>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <sstream>
#include <cassert>
using namespace std;
using I=long long;
struct State{int x,y,d,pad;unsigned char c[16384];};
static_assert(sizeof(State)==16400);
using Hist=array<array<I,5 >,64>;
string base="evidence/stage/";
State readboard(string p){
 ifstream in(p,ios::binary);State s;
 assert(in.read(reinterpret_cast<char*>(&s),sizeof s)&&in.peek()==EOF&&s.pad==0);return s;
}
Hist readhist(int k,I& at){
 ifstream in(base+"terminal"+to_string(k)+".csv");
 string line;getline(in,line);Hist h{};int m=0;
 while(getline(in,line)){
    replace(line.begin(),line.end(),',',' ');istringstream row(line);
    int R,d;I t,n,u,a,f,l,g;assert(row>>R>>t>>d>>n>>u>>a>>f>>l>>g);
    assert(R>=52&&d==m&&d<64&&u==78400*d+350);
    if(!m)at=t;assert(at==t);h[m++]={n,a,f,l,g};
 }
 assert(m>=54);return h;
}
int main(int argc,char**argv){
 assert(argc==3);int p=stoi(argv[1]);
 State s=readboard(base+"c"+to_string(p)+".bin");
 I t,stop;auto h=readhist(p,t);
 I start=t;
 const int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
 const I anchor=stoll(argv[2]);
 cout<<"Start "<<t<<" layer26 "<<h[26][0]<<"\n";
 for(int k=p+1;k<=p+3;k++){
   auto ref=readhist(k,stop);
   while(t<stop){
      if(t==anchor||t==anchor+1048576){
        auto a=readboard(string("evidence/lrrll/crossing-")+(t==anchor?"start":"end")+".bin");
        assert(!memcmp(&s,&a,sizeof s));
        cout<<"Checkpoint "<<t<<" layer26 "<<h[26][0]<<"\n";
      }
      ++t;
      auto&[x,y,d,p,c]=s;
      assert(-63<x&&x<63&&-63<y&&y<63);
      int r=max(abs(x+(d>=2)),abs(y+(d==1||d==2)));
      auto&[n,a,f,l,g]=h[r];
      if(n==0)f=t;else g=max(g,t-l);
      l=t;++n;if(!a&&n>78400*r+350)a=t;
      auto&u=c[(y+64)*128+x+64];
      if(r==26&&n>=2038750&&n<=2038752)cout<<"Visit "<<n<<" at "<<t<<" "<<x<<","<<y<<" "<<"NESW"[d]<<" old "<<int(u)<<"\n";
      d=(d+("LRRLL"[u]=='R'?1:3))%4;
      u=u==4?0:u+1;x+=dx[d];y+=dy[d];
   }
   auto a=readboard(base+"c"+to_string(k)+".bin");
   assert(ref==h&&!memcmp(&s,&a,sizeof s));
   cout<<"Matched "<<k<<" through "<<t<<" layer26 "<<h[26][0]<<" first "<<h[26][1]<<endl;
 }
 assert(t-start==12884901888LL);
 cout<<"Continuous moves verified "<<t-start<<endl;
}
