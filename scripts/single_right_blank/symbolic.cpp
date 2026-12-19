// A single exact symbolic orbit from the blank tape for n = 690 + k,
// k any natural number. No evaluation at a large proxy n is used.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <vector>
using namespace std;
constexpr int L=690, W=4096, O=W/2;
constexpr int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
constexpr int target=68214400;
void check(bool b){if(!b){fputs("symbolic check failed\n",stderr);exit(1);}}

// Number of left departures remaining before R, as b + s*k.
struct Counter {
  int b,s;
  void remove(Counter q) {check(q.b<=b && q.s<=s);b-=q.b;s-=q.s;}
};
static int expected(int n,int x,int y){
  int m=n-2;
  // a = 2, b = 0, c = n-6. A = B = n-4, C = 0.
  if(x>5||y>6)return 0;
  const int paint[][7]={
    {0,m,n-1,0,n-5,n-3,0},
    {0,m,2,1,n-4,n-3,0},
    {0,n-3,n-3,n-1,n-5,n-4,0},
    {0,n-1,n-4,m,n-5,n-4,0},
    {n-4,n-4,m,m,m,0,0},
    {n-3,n-3,0,0,0,0,0},
    {0,0,0,0,0,0,0}
  };
  return paint[y][x+1];
}
int main(){
  vector<Counter> tape(W*W,{L-2,1});
  int x=0,y=0,h=0,radius=0;
  long long time0=0,time1=0;
  for(int r=0;;++r){
    check(x>-O+1&&x<O-2&&y>-O+1&&y<O-2);
    radius=max(radius,max(abs(x),abs(y)));
    int u=x,v=y;
    array<Counter*,4> corner;
    for(int j=0;j<4;j++){
      corner[j]=&tape[(v+O)*W+(u+O)];
      u+=dx[(h+3-j)&3];
      v+=dy[(h+3-j)&3];
    }
    // Choose first minimum at k=0. Confirm coefficient dominance,
    // so the very same corner wins for every k, ties included.
    int w=0;
    for(int j=1;j<4;j++) if(corner[j]->b<corner[w]->b)w=j;
    Counter q=*corner[w];
    for(auto c:corner)c->remove(q);
    time0+=4LL*q.b; time1+=4LL*q.s;
    for(int j=0;j<w;j++){
      corner[j]->remove({1,0}); // forced left for all k
      h=(h+3)&3; x+=dx[h];y+=dy[h];time0++;
    }
    check(corner[w]->b==0&&corner[w]->s==0);
    if(r==target)break; // exactly before departure
    *corner[w]={L-1,1};
    h=(h+1)&3; x+=dx[h];y+=dy[h];time0++;
  }
  check(x==-486&&y==-9&&h==1);
  // Frame north = south. The whole protected strip lies in the board
  // or on untouched blank cells. Expected counters are affine in k.
  int checked=0;
  for(int i=-1;i<=W;i++)for(int j=max(0,i-4);j<=i+6;j++){
    if(i<0&&j<4)continue;
    int a=x-i,b=y-j;
    if(a < -O || b < -O)continue;
    auto z=tape[(b+O)*W+a+O];
    for(int k=0;k<=1;k++){
      int n=L+k;
      int c=expected(n,i,j);
      // All entries are 0, 1, 2, or n-j with fixed j, so no case
      // of the following conversion changes as k increases.
      check(z.b+k*z.s==(c==n-1?n-1:n-2-c));
    }
    checked++;
  }
  printf("n=690+k  right_count=%d  t=%lld+%lld*k  x=%d y=%d h=%d  radius=%d  front=%d\n",
         target,time0,time1,x,y,h,radius,checked);
}
