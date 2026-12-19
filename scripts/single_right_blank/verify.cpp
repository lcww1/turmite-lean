// Independent verifier of blank transients. Read entrances.csv on stdin.
// Emit a sparse projection on a superset of both protected regions.
// One row per length, with a complete consecutive shard passed to main.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using I = long long;
constexpr int W=8192,O=W/2;
constexpr int step[4]={W,1,-W,-1};
void check(bool ok,const char* msg,int n){
  if(!ok){cerr<<"n="<<n<<" "<<msg<<"\n";exit(1);}
}
void verify(int n,int family,I time,I rights,int x,int y,int heading){
  int m=n-2;
  vector<uint16_t> tape(W*W,m);
  int pos=O*W+O,h=0;
  I t=0;
  for(I r=0;;r++){
    // The four consecutive L-departures visit a unit square. A corner
    // with distance d and rank j would be the next R after 4*d+j L's.
    int col=pos%W,row=pos/W;
    check(col>0&&col<W-1&&row>0&&row<W-1,"board exhausted",n);
    int k[4]={pos,pos+step[(h+3)%4],pos+step[(h+3)%4]-step[h],pos-step[h]};
    int next=min(min(4*tape[k[0]],4*tape[k[1]]+1),
                 min(4*tape[k[2]]+2,4*tape[k[3]]+3));
    // Each corner has been decremented once per visit through next-1.
    tape[k[0]]-=(next+3)/4;
    tape[k[1]]-=(next+2)/4;
    tape[k[2]]-=(next+1)/4;
    tape[k[3]]-=next/4;
    pos=k[next%4];
    h=(h+4-next%4)%4;
    t+=next;
    check(tape[pos]==0,"missed R",n);
    if(r==rights)break;
    tape[pos]=n-1;
    h=(h+1)%4;
    pos+=step[h];
    t++;
  }
  check(t==time && pos%W-O==x && pos/W-O==y && h==heading,"clock or pose",n);
  // At these entrances the local incoming direction is west (21) or east
  // (29). Project *every* cell in the protected band, even far ahead.
  int north=(h+(family==21?1:3))%4;
  int vx[4]={0,1,0,-1},vy[4]={1,0,-1,0};
  int east=(north+1)%4;
  cout<<n;
  for(int i=-5;i<=W;i++)for(int j=i-6;j<=i+6;j++){
    int u=x+i*vx[east]+j*vx[north],v=y+i*vy[east]+j*vy[north];
    if(unsigned(u+O)>=W||unsigned(v+O)>=W)continue;
    int d=tape[(v+O)*W+u+O];
    check(0<=d && d<=n-1,"bad counter",n);
    int colour=d==n-1?n-1:m-d;
    if(colour)cout<<' '<<i<<' '<<j<<' '<<colour;
  }
  cout<<endl;
}
int main(int argc,char**argv){
  if(argc!=3)return 2;
  int first=atoi(argv[1]),last=atoi(argv[2]);
  check(first>=7&&first<=last&&last<=689,"range",first);
  string line;getline(cin,line);
  for(int n=7;n<=689;n++){
    check(bool(getline(cin,line)),"missing entry",n);
    replace(line.begin(),line.end(),',',' ');
    istringstream in(line);
    int idx,f,x,y,h;I time,r;
    check(bool(in>>idx>>f>>time>>r>>x>>y>>h)&&idx==n&&(f==21||f==29)&&
          0<=h&&h<4&&time>0&&r>=0&&r<=3000000000LL,"input",n);
    if(n>=first&&n<=last)verify(n,f,time,r,x,y,h);
  }
}
