#include <cstdint>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
using L=long long;
struct State{int x,y,d,pad;uint8_t cells[16384];};
static_assert(sizeof(State)==16400);
inline unsigned delta(State&s,int j,unsigned &sign){
  unsigned a=s.cells[j];
  s.cells[j]=a==4?0:a+1;
  constexpr unsigned masks[5]={24,12,6,3,17};sign^=((masks[PHASE]<<1)>>a);
  return sign&2;
}
int main(int argc,char**argv){
 assert(argc==6||argc==7);
 State s;auto f=fopen(argv[1],"rb");assert(f&&fread(&s,sizeof s,1,f)==1&&fclose(f)==0);
 auto out=fopen(argv[2],"wb");assert(out);
 int count=atoi(argv[4]),offset=atoi(argv[5]);
 int j=(s.y+64)*128+s.x+64;unsigned sign=s.d;
 assert(!s.pad && (s.d==0||s.d==2));
 for(auto k:s.cells)assert(k<5);
 for(int b=0;b<count;b++){
  assert(fwrite(&s,sizeof s,1,out)==1);
  int len=(argc==7&&b==count-1)?atoi(argv[6]):(1<<21);assert(len>0&&len<=(1<<21)&&len%8==0);for(int k=0;k<len;k+=8){
   if(j<128*4||j>=128*124||j%128<4||j%128>=124){fprintf(stderr,"guard %d %d\n",j,b);return 4;}
   // Four moves have alternating horizontal and vertical axes. Each read of
   // a right-turn colour reverses the sign relative to four successive left turns.
   #pragma clang loop unroll(full)
   for(int u=0;u<2;u++){
     j+= int(delta(s,j,sign))-1;
     j+= (int(delta(s,j,sign))-1)*128;
     j+= 1-int(delta(s,j,sign));
     j+= (1-int(delta(s,j,sign)))*128;
   }
  }
  s.x=j%128-64;s.y=j/128-64;s.d=sign&2;
  if(!((b+1)%16384)||b+1==count){
    assert(!fflush(out));fprintf(stderr,"%lld,%d,%d,%d,%.2f\n",(L(offset+b)<<21)+len,s.x,s.y,s.d,clock()/double(CLOCKS_PER_SEC));
  }
 }
 assert(fclose(out)==0);
 auto term=fopen(argv[3],"wb");assert(term&&fwrite(&s,sizeof s,1,term)==1&&fclose(term)==0);
}
