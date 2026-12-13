// Verify one blank-start period, including minimality and all three onsets.
// Positive y is north. A saved time is the number of completed physical moves.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using T = long long;
static void require(bool ok,const char *msg){
  if(!ok){fprintf(stderr,"%s\n",msg);exit(1);}
}
constexpr int W=8192, O=W/2;
constexpr int dx[4]={0,1,0,-1}, dy[4]={1,0,-1,0};
struct Head {int x=0,y=0,h=0;};
struct State {
  int n;
  Head a;
  vector<uint16_t> b;
  State(int length):n(length),b(size_t(W)*W,0){}
  bool in(int x,int y)const{return unsigned(x+O)<W&&unsigned(y+O)<W;}
  int index(int x,int y)const{return (y+O)*W+x+O;}
  int at(int x,int y)const{return in(x,y)?b[index(x,y)]:0;}
  int read()const{return at(a.x,a.y);}
  void step(){
    require(in(a.x,a.y),"Board boundary reached");
    auto &c=b[index(a.x,a.y)];
    a.h=(a.h+(c==n-2?1:3))&3;
    c=(c+1==n)?0:c+1;
    a.x+=dx[a.h];a.y+=dy[a.h];
  }
  void undo(){
    a.x-=dx[a.h];a.y-=dy[a.h];
    require(in(a.x,a.y),"Inverse left board");
    auto &c=b[index(a.x,a.y)];
    c=c==0?n-1:c-1;
    a.h=(a.h+(c==n-2?3:1))&3;
  }
};
struct Result {
  int u,v,rights,cells;
  T comparisons;
};
Result verify(const State& s,int p,bool emit){
  State t=s;
  vector<int> directions;
  set<pair<int,int>> dep;
  int rights=0;
  for(int j=0;j<p;j++){
    const auto a=t.a;
    dep.emplace(a.x,a.y);
    if(emit) printf("%d,%d,%d,%d,%d\n",j,a.x,a.y,a.h,t.read());
    rights+=t.read()==s.n-2;
    t.step();
    directions.push_back(t.a.h);
  }
  const int u=t.a.x-s.a.x,v=t.a.y-s.a.y;
  require((u||v)&&t.a.h==s.a.h,"Pose does not translate");
  T checks=0;
  for(auto [x,y]:dep){
    while(s.in(x,y)){
      require(s.at(x,y)==t.at(x+u,y+v),"Forward ray mismatch");
      checks++;
      x+=u; y+=v;
    }
  }
  // A cyclic shift symmetry would also give one at gcd(shift,p).
  for(int q=1;q<p;q++) if(p%q==0){
    bool mismatch=false;
    for(int i=q;i<p;i++) if(directions[i]!=directions[i-q]){mismatch=true;break;}
    require(mismatch,"Smaller direction period");
  }
  return {u,v,rights,int(dep.size()),checks};
}
int main(int argc,char** argv){
  require(argc==4,"usage: replay length witness period");
  int n=atoi(argv[1]),p=atoi(argv[3]); T t=atoll(argv[2]);
  require(n>=7&&n<=690&&p>0&&p<=1000000&&t>0&&t<100000000000000LL,"Argument out of range");
  State a(n);
  for(T i=0;i<t;i++)a.step();
  auto r=verify(a,p,false);
  State b=a;for(int j=0;j<p;j++)b.step();
  T path=0,pose=0,full=0;
  for(T i=t;i>0;--i){
    a.undo(); b.undo();
    bool same=a.a.x+r.u==b.a.x && a.a.y+r.v==b.a.y;
    bool facing=same && a.a.h==b.a.h;
    if(!full&&(!facing||a.read()!=b.read()))full=i;
    if(!pose&&!facing)pose=i;
    if(!same){path=i;break;}
  }
  require(path>0&&pose>=path&&full>=pose,"Could not bracket onset");
  for(T i=path-1;i<full;i++)a.step();
  printf("phase,x,y,incoming_heading,read\n");
  auto e=verify(a,p,true);
  require(e.u==r.u&&e.v==r.v,"Drift changed");
  fprintf(stderr,"%d %lld %d %d %d %lld %lld %lld %d %d %d %d %d %d %lld\n",
          n,t,p,e.u,e.v,path,pose,full,a.a.x,a.a.y,a.a.h,a.read(),e.rights,e.cells,e.comparisons);
}
