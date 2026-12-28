// Independent, serial cross-check of Metal. Use flat offsets, the literal atlas
// word and the parity-specific two incident corners instead of the box formula.
#include <cassert>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using L = long long;
using namespace std;
struct State {int x,y,d,pad; uint8_t b[96*96];};
struct Cell {int ring; unsigned char phase;};
struct Ring {L read=0,c=0,peak=LLONG_MIN,tp=0,rel=LLONG_MIN,tr=0,rc=0,cut=0,first=0,firstrel=0;};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int n=atoi(argv[1]);assert(n>=18&&n<=36);
 static Cell board[96*96];Ring a[49];
 for(int j=0;j<96*96;j++){
  int x=48-j%96,y=48-j/96;
  auto norm=[](int x,int y){return max(abs(x),abs(y));};
  board[j].ring=(x+y)%2==0?max(norm(x,y),norm(x-1,y-1)):max(norm(x-1,y),norm(x,y-1));
 }
 int pos=4656,d=0;const int step[]={96,-1,-96,1};
 const int left[]={1,1,0,0,1};
 for(L t=1;t<=(1LL<<n);++t){
   auto &cell=board[pos];auto &s=a[cell.ring];assert(cell.ring<48);int l=left[cell.phase];
   ++s.read;
   if(s.read==99*(8*cell.ring-4))s.cut=t;
   if(!l){
     ++s.c;
     L x=5*s.c-2*s.read,y=99*s.c-40*s.read;
     if(x>s.peak){s.peak=x;s.tp=t;}
     if(y>s.rel){s.rel=y;s.tr=t;s.rc=s.c;}
     if(x>0&&!s.first)s.first=t;if(y>0&&!s.firstrel)s.firstrel=t;
   }
   d=(d+(l?1:3))%4;cell.phase=(cell.phase+1)%5;pos+=step[d];
 }
 State final={pos%96-48,pos/96-48,(4-d)%4,0,{}};
 for(int i=0;i<96*96;i++) final.b[i]=board[i].phase;
 FILE*f=fopen(argv[2],"rb");State gpu;assert(f&&fread(&gpu,sizeof(gpu),1,f)==1);fclose(f);
 assert(final.x==gpu.x && final.y==gpu.y && final.d==gpu.d && !gpu.pad && equal(final.b,final.b+96*96,gpu.b));
 f=fopen(argv[3],"w");assert(f);fprintf(f,"ring,reads,crossings,maxZ,firstMax,maxRelaxed,firstRelaxed,cAtRelaxed,firstPositive,firstRelaxedPositive,matureAt\n");
 for(int j=1;j<48;j++){auto &s=a[j];if(s.c)fprintf(f,"%d,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",j,s.read,s.c,s.peak,s.tp,s.rel,s.tr,s.rc,s.first,s.firstrel,s.cut);}
 fclose(f);
 puts("Final full board, position and heading matched Metal.");
}
