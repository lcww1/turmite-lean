// Compare the ordered winning corner at every compressed right.
// Scouting only. Neither these results nor the C++ program are proof inputs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
constexpr int radius=4096, width=2*radius;
constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
struct Cell { uint16_t u,v; };
struct Row { int n; int64_t count; };
struct Scan {
  vector<Cell> cells;
  vector<int> touched;
  Scan() : cells(width*width,{0,0}) {}

  void compare(Row lo,Row hi) {
    const int64_t cap=min(lo.count,hi.count);
    const int m=lo.n-2, n=hi.n-2;
    int x=0,y=0,h=0,xmin=0,xmax=0,ymin=0,ymax=0,ls=1,hs=1;
    int64_t ta=0,tb=0,i=0;
    for (;;++i) {
      if(x<=-radius+1 || x>=radius-2 || y<=-radius+1 || y>=radius-2)
        throw runtime_error("scout boundary");
      int u=x,v=y;
      array<Cell*,4> corners;
      int a=0,b=0;
      for(int j=0;j<4;++j) {
        int index=(v+radius)*width+u+radius;
        Cell &cell=cells[index];
        // The high bit is a presence flag, including for (0,0) distances.
        if(cell.u==0) {
          touched.push_back(index);
          cell={uint16_t(m+32768),uint16_t(n)};
          xmin=min(xmin,u);xmax=max(xmax,u);ymin=min(ymin,v);ymax=max(ymax,v);
        }
        corners[j]=&cell;
        if(cell.u<corners[a]->u) a=j;
        if(cell.v<corners[b]->v) b=j;
        u+=dx[(h+3-j)&3];v+=dy[(h+3-j)&3];
      }
      if(a!=b) break;
      int q=corners[a]->u-32768,r=corners[a]->v;
      for(int j=0;j<4;++j) {
        auto& cell=*corners[j];
        cell.u-=q+(j<a);
        cell.v-=r+(j<a);
        if(cell.u<32768 || cell.u>32768+m+1 || cell.v>n+1)
          throw runtime_error("bad subtraction");
        if(hi.n>lo.n){
          int d=int(cell.v)-(int(cell.u)-32768);
          if(d%(hi.n-lo.n)!=0)throw runtime_error("inexact slope");
          int slope=d/(hi.n-lo.n);
          ls=min(ls,slope);hs=max(hs,slope);
        }
      }
      ta+=4*q+a;tb+=4*r+a;
      for(int j=0;j<a;++j) { h=(h+3)&3;x+=dx[h];y+=dy[h]; }
      if(i==cap){++i;break;}
      *corners[a]={uint16_t(32768+m+1),uint16_t(n+1)};
      h=(h+1)&3;x+=dx[h];y+=dy[h];++ta;++tb;
    }
    cout<<lo.n<<','<<hi.n<<','<<cap<<','<<min(i,cap)<<','<<(i>cap)
        <<','<<ta<<','<<tb<<','<<x<<','<<y<<','<<h<<','<<xmin<<','<<xmax<<','
        <<ymin<<','<<ymax<<','<<ls<<','<<hs<<'\n'<<flush;
    for(auto index:touched)cells[index]={0,0};
    touched.clear();
  }
};

int main(){
  Scan s;
  cout<<"lo,hi,cap,common,through_pending,clock_lo,clock_hi,x,y,h,xmin,xmax,ymin,ymax,min_slope,max_slope\n";
  Row a{},b{};
  while(cin>>a.n>>a.count>>b.n>>b.count){
    if(a.n<7 || a.n>b.n || b.n>=690 || min(a.count,b.count)<=0)
      throw runtime_error("bad request");
    s.compare(a,b);
  }
  return cin.eof()?0:1;
}
