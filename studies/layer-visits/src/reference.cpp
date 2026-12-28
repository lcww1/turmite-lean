// Read a full LLRRL checkpoint. Emit complete starting states for 2^18-step blocks.
// Reserve a guard band. The current site must be within the inner square at
// each 8-move check. Metal separately guards and compares every block.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
struct State{int x,y,d,pad;uint8_t cells[9216];};
static_assert(sizeof(State)==9232);
int main(int argc,char**argv){
 assert(argc==6);
 State s; auto f=fopen(argv[1],"rb"); assert(f&&fread(&s,sizeof s,1,f)==1&&fclose(f)==0);
 auto out=fopen(argv[2],"wb");assert(out);
 int count=atoi(argv[4]),offset=atoi(argv[5]);
 int j=(s.y+48)*96+s.x+48,d=s.d;
 const int step[4]={96,1,-96,-1};
 assert(!s.pad && j>=0 && j<9216 && d>=0 && d<4);
 for(auto k:s.cells)assert(k<5);
 for(int b=0;b<count;b++){
  assert(fwrite(&s,sizeof s,1,out)==1);
  for(int k=0;k<(1<<18);k+=8){
   if(j<96*8||j>=96*88||j%96<8||j%96>=88){fprintf(stderr,"guard %d %d\n",j,b);return 4;}
   #pragma clang loop unroll(full)
   for(int u=0;u<8;u++){
    unsigned a=s.cells[j]; unsigned v=a+1;
    s.cells[j]=v==5?0:v;
    d=(d-1+((a&2)))&3;
    j+=step[d];
   }
  }
  s.x=j%96-48;s.y=j/96-48;s.d=d;
  if(!((b+1)%16384)||b+1==count) {
   assert(!fflush(out));fprintf(stderr,"%lld,%d,%d,%d,%.2f\n",(long long)(offset+b+1)<<18,s.x,s.y,d,clock()/double(CLOCKS_PER_SEC));
  }
 }
 assert(fclose(out)==0);
 auto term=fopen(argv[3],"wb");assert(term&&fwrite(&s,sizeof s,1,term)==1&&fclose(term)==0);
}
