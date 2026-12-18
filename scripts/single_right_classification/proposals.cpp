// Untrusted input generator for the Lean proof jobs. A proposal is never
// a theorem. Every boundary must be identified by the final joining proof.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
constexpr int O=736, W=2*O+4, stride=983040;
constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
void require(bool ok){if(!ok)abort();}
int main(int argc,char**argv){
  require(argc==2);
  vector<int> a(W*W,2736);
  int x=0,y=0,h=0,bottom=-1,top=0;
  long long t=0,s=0;
  for(int i=0;;++i){
    int bx=x-(h<2), by=y-(h==0||h==3);
    bottom=min(bottom,by); top=max(top,by+1);
    require(bx>=-O-1 && bx+1<W-O-1 && bottom>=-O && top<W-O);
    if(i>0 && i%stride==0){
      auto path=string(argv[1])+"/"+to_string(i/stride)+".txt";
      FILE* f=fopen(path.c_str(),"w"); require(f!=nullptr);
      fprintf(f,"%d %d %d %lld %lld %d %d\n",bx+O+1,by,h,t,s,top-bottom+1,by-bottom);
      for(int j=bottom;j<=top;++j){
        bool wrote=false;
        for(int r=5*((W-1)/5);r>=0;r-=5){
          uint64_t w=0;
          for(int k=4;k>=0;--k) w=(w<<12)|(r+k<W ? a[(j+O)*W+r+k]^2736 : 0);
          if(w || wrote || r==0){
            fprintf(f,"%s%llu",wrote?" ":"",(unsigned long long)w); wrote=true;
          }
        }
        fputc('\n',f);
      }
      require(fclose(f)==0);
    }
    array<int*,4> cells;
    int u=x,v=y;
    for(int j=0;j<4;++j){
      cells[j]=&a[(v+O)*W+u+O+1];
      u+=dx[(h+3-j)&3];v+=dy[(h+3-j)&3];
    }
    int w=0;
    for(int j=1;j<4;++j)if(*cells[j]<*cells[w])w=j;
    int q=*cells[w];
    for(int j=0;j<4;++j){
      *cells[j]-=q+(j<w);
      require(*cells[j]>=0 && *cells[j]%2048<=689);
    }
    t+=4*q+w; s+=4*(q/2048);
    for(int j=0;j<w;++j){h=(h+3)&3;x+=dx[h];y+=dy[h];}
    if(i==68214400)break;
    *cells[w]=2737;
    h=(h+1)&3; x+=dx[h];y+=dy[h];++t;
  }
  printf("clock=%lld+%lld*k x=%d y=%d heading=%d extent=%d..%d\n",
         t-2048*s,s,x,y,h,bottom,top);
  require(t-2048*s==47448890655LL && s==68768320 && x==-486 && y==-9 && h==1);
}
