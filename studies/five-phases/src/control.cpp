// Scalar control for early face vectors and all-subinterval accounting.
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <string>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);int p=atoi(argv[1]);assert(0<=p&&p<5);
 const string r[]={"LLLRR","LLRRL","LRRLL","RRLLL","RLLLR"};
 int x=0,y=0,d=0,dx[]={0,1,0,-1},dy[]={1,0,-1,0},S=0,H=0,A=0,G=0,E=0,T=0,R=0;
 int face[128][128]={},board[128][128]={};
 for(int t=1;t<=1<<30;t++){
  int i=x+(d==2||d==3),j=y+(d==1||d==2);
  assert(max(abs(i),abs(j))<64&&max(abs(x),abs(y))<64);
  ++face[i+64][j+64]; if(i||j){A++;S+=20;}else{if(A>G){G=A;E=t;}A=0;}
  auto& c=board[x+64][y+64];bool right=r[p][c]=='R';
  if(right){++T;S-=49;}S=max(0,S);H=max(H,S);
  d=(d+(right?1:3))%4;c=(c+1)%5;x+=dx[d];y+=dy[d];
  R=max({R,abs(x),abs(y)});
 }
 printf("%d %d %d %d %d %d %d %d\n",x,y,d,T,H,G,E,R);
 for(int i=0;i<128;i++)for(int j=0;j<128;j++)if(face[i][j])printf("%d %d %d\n",i-64,j-64,face[i][j]);
}
